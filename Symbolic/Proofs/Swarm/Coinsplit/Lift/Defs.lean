/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs
public import LibsignalBinary.Specifications.LibsignalE2E.StateXModel
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.World.TopPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Slots.S1CoinSplitAlgebra -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.Cli.World.HeldRecPure
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPure
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPureA
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Coin-Split Lift Definitions

Defines `GoodStepCut`, the cut-polymorphic CLI liveness invariant `CliLiveAtCli`,
`InitClearLeakSpec`, and `BinarySessionDecryptOk`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.Coinsplit.Lift

section

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open Symbolic.Swarm.CREF
open Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng)

/-- Single-step hardware-cut shape for an appended block `blk_hw` at call index `k`. -/
inductive GoodStepCut (ok : Nat → Bool) (k : Nat) : List MachineEvent → Prop where
  | leaks {leaks : List MachineEvent} :
      (∀ e ∈ leaks, ∃ x, e = .leak x) → GoodStepCut ok k leaks
  | callRecvFail {w : HwBytes} : ok k = false → GoodStepCut ok k [.recv w]
  | callSendFail {pt : HwBytes} {mid : List MachineEvent} :
      (∀ ev ∈ mid, eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt) →
      ok k = false → GoodStepCut ok k (.pt pt :: mid)
  | callSendOk {pt : HwBytes} {mid : List MachineEvent} {out_ev : MachineEvent} :
      (∀ ev ∈ mid, eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt) →
      eventKind out_ev = .send → ok k = true → GoodStepCut ok k (.pt pt :: mid ++ [out_ev])
  | callRecvAccept {w : HwBytes} {mid : List MachineEvent} {out_ev : MachineEvent} :
      (mid = [] ∨ ∃ coins, mid = [.rng coins] ∧ coins.length = 32) →
      eventKind out_ev = .accept → ok k = true → GoodStepCut ok k (.recv w :: mid ++ [out_ev])
  | callInit34 {blob : HwBytes} {ds : List HwBytes} :
      ds.length = 34 → ds[0]?.map List.length = some 32 →
      ds[33]?.map List.length = some 32 → ok k = true →
      GoodStepCut ok k (.recv blob :: ds.map MachineEvent.rng)

/-- Cut-polymorphic CLI liveness invariant at `σ_acc`: `NoAdjRng σ_acc`, existence of a clean
`ExplainsCli` witness on `σ_acc`, and `PureCRel ∧ COpkRelC` on every clean `ExplainsCli` cut `τ'`
of `σ_acc`. -/
structure CliLiveAtCli (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (t_clean : CliTurn) (accepted : List HwBytes) (σ_acc : List MachineEvent) : Prop where
  noAdjRng : NoAdjRng σ_acc
  witness : ∃ τ_acc g ms,
    ExplainsCli interp r S who ok σ_acc τ_acc g ms ∧ ¬ ReadCollision interp r S g ms τ_acc
  cutRel : ∀ τ',
    (∃ g' ms', ExplainsCli interp r S who ok σ_acc τ' g' ms' ∧ ¬ ReadCollision interp r S g' ms' τ') →
    PureCRel interp r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ' ∧
    COpkRelC interp r S who ok (t_clean.opkUsed r) τ'

theorem explainsCli_toClean {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {σ τ : List MachineEvent} {g : Ghost} {ms : List Move}
    (hex : ExplainsCli interp r S who ok σ τ g ms) (hnrc : ¬ ReadCollision interp r S g ms τ) :
    Clean interp r S who ok g ms τ := by
  unfold ExplainsCli OutcomeFaithfulCli Clean ExplainsMoves at *
  tauto

/-- Every inhabited clean `ExplainsCli` cut `τ'` of `σ_acc` satisfies `TopPure.CliLiveAt`. -/
theorem CliLiveAtCli.cliLiveAt_of_cut {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t_clean : CliTurn} {accepted : List HwBytes} {σ_acc τ' : List MachineEvent}
    (hlive : CliLiveAtCli interp r S who ok t_clean accepted σ_acc)
    (hinh : ∃ g' ms', ExplainsCli interp r S who ok σ_acc τ' g' ms' ∧
      ¬ ReadCollision interp r S g' ms' τ') :
    CliLiveAt interp r S who ok t_clean accepted τ' := by
  obtain ⟨g', ms', hex', hnrc'⟩ := hinh
  obtain ⟨hrel, hopk⟩ := hlive.cutRel τ' ⟨g', ms', hex', hnrc'⟩
  exact ⟨⟨g', ms', explainsCli_toClean hex' hnrc'⟩, hrel, hopk⟩

/-- Base `init`, `clearSession`, and `leaks` stepping specification for `CliLiveAtCli`. -/
@[expose] def InitClearLeakSpec : Prop :=
  (∀ {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics},
      ProtocolSetupWF r → SemReady interp' r S →
      ∀ (who : List Participant) (ok : Nat → Bool),
        CliLiveAtCli interp' r S who ok (CliTurn.init (initDirs interp' r)) [] []) ∧
  (∀ {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
      {who : List Participant} {ok : Nat → Bool}
      {t_clean : CliTurn} {accepted : List HwBytes} {σ_acc : List MachineEvent}
      (p : Participant),
      CliLiveAtCli interp' r S who ok t_clean accepted σ_acc →
      CliLiveAtCli interp' r S who ok (t_clean.clearSession r p) accepted σ_acc) ∧
  (∀ {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
      {who : List Participant} {ok : Nat → Bool}
      {t_clean : CliTurn} {accepted : List HwBytes} {σ_acc leaks : List MachineEvent},
      ProtocolSetupWF r →
      (∀ e ∈ leaks, ∃ k, KeyInDirsV1 r t_clean k ∧ e = .leak k) →
      CliLiveAtCli interp' r S who ok t_clean accepted σ_acc →
      CliLiveAtCli interp' r S who ok t_clean accepted (σ_acc ++ leaks))

/-- Binary session-decryption hypotheses for whisper or RPK-promote receive steps. -/
@[expose] def BinarySessionDecryptOk (interp' : ExternInterpretation) (P : PEParams)
    (r : ProtocolSetup) (accepted sent : List HwBytes) (records : Participant → Option HwBytes)
    (me : Participant) (st st' : PqParty) (d_me : DirectorySnapshot)
    (x : RecordExtras) (g_st : GhostState HwBytes)
    (w inner_wire out : HwBytes) (inner : SignalMessage) (rc : BitVec 256) : Prop :=
  (me = r.alice ∨ me = r.bob) ∧
  PqPartyInv interp' P r accepted me st d_me ∧
  PqxdhPartyInSpecDomain P st ∧
  st.session = some (x, g_st) ∧
  records me = some (encodeRecordUnderExtras (fun _ => x) g_st) ∧
  (encodeRecordUnderExtras (fun _ => x) g_st).length < 2 ^ 32 - 2 ^ 20 ∧
  PqFromHonest sent inner_wire ∧
  SignalMessage.tryFrom protoSignalCodec inner_wire = .ok inner ∧
  ((w = wireWhisperTag :: inner_wire ∧
      pqRecvWhisperModel P st inner_wire rc = some (some (st', out))) ∨
    (∃ q, parsePreKeyWire w = some q ∧ inner_wire = q.message ∧ PqFieldsMatch x g_st q ∧
      pqRecvMatchingFieldsModel P st x g_st q rc = some (some (st', out))))

end

namespace L02

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.COMPOSED.CompTrace (RndE)
open Symbolic.Swarm.CREF hiding callCount_append callCount_eq_callStarts_length
open Symbolic.Swarm.CREF.CliPure
open Symbolic.Swarm.CREF.CliPure.IniPure (vis_length_le_three_of_bob_or_dec)
open Symbolic.Swarm.Coinsplit.S1
open Symbolic.Swarm.Coinsplit.Lift

section Helpers
variable {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool} {g g₁ : Ghost}

/-! ## Prefix Transport and `.single` `.rng` Origin -/

private theorem drop_eq_cons_of_getElem? {α : Type} {xs : List α} {j : Nat} {x : α}
    (hj : xs[j]? = some x) : xs.drop j = x :: xs.drop (j + 1) := by
  have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [← List.cons_getElem_drop_succ (h := hlt)]
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hj; rw [hj]

private theorem exists_randTerm_lt_of_mem_newRandoms {tr tr' : ExecTrace}
    {p : _root_.DY.Bytes × Nat} (hp : p ∈ newRandoms tr tr') :
    ∃ ts sz, ts < tr'.length ∧ p.1 = randTerm ts sz := by
  obtain ⟨ts, hts_mem, hmap⟩ := List.mem_filterMap.mp hp
  obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
  unfold newIndices at hts_mem; rw [List.mem_range'_1] at hts_mem
  exact ⟨ts, e.length, by omega, rfl⟩

private theorem single_rng_mem_vis_randTerm_lt {tr : ExecTrace} {m : Move}
    {v : VisEntry} {t : _root_.DY.Bytes}
    (hv : v ∈ m.vis tr) (hk : v.kind = .rng) (hl : v.layout = .single) (ht : v.terms = [t]) :
    ∃ ts sz, ts < (m.next tr).length ∧ t = randTerm ts sz := by
  have fromNr : ∀ {q : _root_.DY.Bytes × Nat}, q ∈ newRandoms tr (m.next tr) →
      [q.1] = [t] → ∃ ts sz, ts < (m.next tr).length ∧ t = randTerm ts sz := fun hq hqt =>
    List.singleton_injective hqt ▸ exists_randTerm_lt_of_mem_newRandoms hq
  have fromEnc : ∀ {w : Option (Nat × Nat)} {b : Bool}, v ∈ encVis tr (m.next tr) w b →
      ∃ ts sz, ts < (m.next tr).length ∧ t = randTerm ts sz := @fun w b he => by
    rcases List.mem_append.mp he with hd | hs
    · rcases hnr : newRandoms tr (m.next tr) with _ | ⟨_, rest⟩
      · rw [hnr] at hd; cases hd
      · rw [hnr, encDraws] at hd; rcases List.mem_cons.mp hd with rfl | hrest
        · cases hk
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrest
          exact fromNr (by rw [hnr]; exact .tail _ (List.mem_of_mem_filter hq)) ht
    · cases b with | false => simp at hs | true =>
      simp only [↓reduceIte, encSend] at hs
      cases hls : lastSent tr (m.next tr) with | none => simp [hls] at hs | some _ =>
        rw [hls] at hs; cases w <;> (rcases List.mem_singleton.mp hs with rfl; cases hk)
  have fromDec : ∀ {si mi : Nat} {w : Bool}, v ∈ decVis tr (m.next tr) si mi w →
      ∃ ts sz, ts < (m.next tr).length ∧ t = randTerm ts sz := @fun si mi w hd => by
    unfold decVis at hd
    rcases List.mem_append.mp hd with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases hm : tr.getMessageSentAt mi with _ | _ <;> simp [hm] at h1; subst h1; cases hk
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2; exact fromNr hq ht
    · rcases hp : receivedPlaintext tr (m.next tr) with _ | _ <;> simp [hp] at h3; subst h3; cases hk
  unfold Move.vis at hv
  rcases List.mem_append.mp hv with hown | hexp
  · cases m with
    | aliceStart _ _ _ _ _ _ =>
      rcases List.mem_cons.mp (List.mem_of_mem_take hown) with rfl | hd; · cases hk
      rcases hnr : (newRandoms tr _).map Prod.fst with _ | ⟨ek, _ | ⟨ent, rest⟩⟩
      · rw [hnr] at hd; cases hd
      · rw [hnr] at hd; rcases List.mem_singleton.mp hd with rfl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (by rw [hnr]; exact .head _); exact fromNr hp ht
      · rw [hnr] at hd; simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | hkc | hdhs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (by rw [hnr]; exact .head _); exact fromNr hp ht
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; cases hl
        · obtain ⟨_, hdhsA, rfl⟩ := List.mem_map.mp hdhs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (by rw [hnr]; exact .tail _ (.tail _ (List.mem_of_mem_take hdhsA)))
          exact fromNr hp ht
    | bobStart _ _ _ _ _ _ _ _ =>
      unfold bobVis at hown
      rcases List.mem_append.mp (List.mem_of_mem_take hown) with h12 | h3
      · rcases List.mem_cons.mp h12 with rfl | h2; · cases hk
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2; exact fromNr hq ht
      · rcases hp : receivedPlaintext tr _ with _ | _ <;> rw [hp] at h3
        · cases h3
        · rcases List.mem_singleton.mp h3 with rfl; cases hk
    | encrypt _ _ _ _ _ | encryptAbort _ _ | encryptFail _ _ _ => exact fromEnc hown
    | decrypt _ _ _ _ _ _ | decryptSkipped _ _ _ _ _ _ _ => exact fromDec hown
    | reject _ =>
      rcases List.mem_cons.mp hown with rfl | hd; · cases hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; cases hl
    | setup _ _ _ | compromiseIK _ _ | compromiseSPK _ _ | compromisePQSPK _ _
    | compromiseOPK _ _ | exposeKey _ _ _ | exposeSpqr _ _ | exposeSkipped _
    | attackerSend _ | brkDH | brkKEM => cases hown
  · rw [xpl_exposures_kind hexp] at hk; cases hk

private theorem runTrace_next_take_le {ms : List Move} {i : Nat} {m : Move}
    (hi : ms[i]? = some m) :
    (m.next (runTraceMoves r (ms.take i))).length ≤ (runTraceMoves r ms).length := by
  have htr : runTraceMoves r (ms.take (i + 1)) = m.next (runTraceMoves r (ms.take i)) := by
    rw [List.take_add_one, hi, Option.toList, CREF.runTrace_snoc]
  rw [← htr]; exact _root_.DY.Trace.length_le _ _ (runTrace_take_le r ms (i + 1))

private theorem prefix_move_reduce {ms₀ ms_pre : List Move} {i : Nat} {m' : Move}
    (hms : ms_pre = ms₀ ∨ ms_pre = Sanitize.sanitizeMoves (setupTrace r) ms₀)
    (hmi : ms_pre[i]? = some m') :
    ∃ m, ms₀[i]? = some m ∧
      runTraceMoves r (ms_pre.take i) = runTraceMoves r (ms₀.take i) ∧
      runVis r (ms_pre.take i) = runVis r (ms₀.take i) ∧
      m'.vis (runTraceMoves r (ms₀.take i)) = m.vis (runTraceMoves r (ms₀.take i)) ∧
      m'.next (runTraceMoves r (ms₀.take i)) = m.next (runTraceMoves r (ms₀.take i)) := by
  rcases hms with rfl | rfl
  · exact ⟨m', hmi, rfl, rfl, rfl, rfl⟩
  · rw [Sanitize.getElem?_sanitizeMoves] at hmi
    rcases hm₀ : ms₀[i]? with _ | m; · simp [hm₀] at hmi
    simp only [hm₀, Option.map_some, Option.some.injEq] at hmi; subst hmi
    have htr_eq := (xpl_runTrace_eq r (ms₀.take i)).symm
    exact ⟨m, rfl, by rw [Sanitize.sanitizeMoves_take, Sanitize.runTrace_sanitizeMoves],
      by rw [Sanitize.sanitizeMoves_take, Sanitize.runVis_sanitizeMoves],
      by rw [htr_eq, Sanitize.clearStuckWrap_vis], by rw [htr_eq, Sanitize.clearStuckWrap_next]⟩

/-! ## Suffix `runMoves` Decomposition and `callCount` Uniqueness -/

private theorem gamma_length_of_rng_single_match {coins : HwBytes} {v : VisEntry}
    {t : _root_.DY.Bytes} (hme : EventMatchesEntry interp r S g (.rng coins) v)
    (hl : v.layout = .single) (ht : v.terms = [t]) : (gamma interp S g t).length = coins.length := by
  have h2 := hme.2; dsimp only [eventBytes] at h2; rw [hl, ht] at h2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2; rw [h2]

private theorem runMoves_decomp_at {δ : List Move} {tr : ExecTrace} {j : Nat} {m : Move}
    (hj : δ[j]? = some m) :
    let tr_j := (runMoves (δ.take j) tr).1
    (runMoves δ tr).2 =
      (runMoves (δ.take j) tr).2 ++ m.vis tr_j ++ (runMoves (δ.drop (j + 1)) (m.next tr_j)).2 := by
  dsimp only
  conv_lhs => rw [← List.take_append_drop j δ, drop_eq_cons_of_getElem? hj]
  rw [TR.runMoves_append, runMoves_cons_snd, List.append_assoc]

private theorem mem_runMoves_iff {δ : List Move} {tr : ExecTrace} {v : VisEntry} :
    v ∈ (runMoves δ tr).2 ↔
      ∃ (j : Nat) (m : Move), δ[j]? = some m ∧ v ∈ m.vis (runMoves (δ.take j) tr).1 := by
  induction δ generalizing tr with
  | nil => simp [runMoves]
  | cons m₀ rest ih =>
    rw [runMoves_cons_snd, List.mem_append]; constructor
    · rintro (hv | hv)
      · exact ⟨0, m₀, rfl, hv⟩
      · obtain ⟨j, m, hj, hvm⟩ := ih.mp hv; exact ⟨j + 1, m, hj, hvm⟩
    · rintro ⟨_ | j', m, hj, hvm⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact Or.inl hvm
      · exact Or.inr (ih.mpr ⟨j', m, hj, hvm⟩)

private theorem take_split_at {δ : List Move} {j d : Nat} {m : Move} (hj : δ[j]? = some m) :
    δ.take (j + 1 + d) = δ.take j ++ (m :: (δ.drop (j + 1)).take d) := by
  have hlt : j < δ.length := (List.getElem?_eq_some_iff.mp hj).1
  conv_lhs => rw [← List.take_append_drop j δ, drop_eq_cons_of_getElem? hj]
  rw [List.take_append, List.take_of_length_le (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  rw [show j + 1 + d - j = d + 1 by omega, List.take_succ_cons]

private theorem callCount_two_lt_le {δ : List Move} (tr : ExecTrace)
    {j₁ j₂ : Nat} {m₁ m₂ : Move} (hlt : j₁ < j₂) (hj₁ : δ[j₁]? = some m₁) (hj₂ : δ[j₂]? = some m₂) :
    callCount (m₁.vis (runMoves (δ.take j₁) tr).1) +
      callCount (m₂.vis (runMoves (δ.take j₂) tr).1) ≤ callCount (runMoves δ tr).2 := by
  rw [runMoves_decomp_at hj₁]
  have hd_get : (δ.drop (j₁ + 1))[j₂ - (j₁ + 1)]? = some m₂ := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]; exact hj₂
  have htr₂ : (runMoves ((δ.drop (j₁ + 1)).take (j₂ - (j₁ + 1)))
      (m₁.next (runMoves (δ.take j₁) tr).1)).1 = (runMoves (δ.take j₂) tr).1 := by
    have hsplit := take_split_at (d := j₂ - (j₁ + 1)) hj₁
    rw [show j₁ + 1 + (j₂ - (j₁ + 1)) = j₂ by omega] at hsplit
    rw [hsplit, TR.runMoves_append, runMoves_cons_fst]
  have hsub := runMoves_decomp_at hd_get (tr := m₁.next (runMoves (δ.take j₁) tr).1)
  dsimp only at hsub ⊢; rw [hsub, htr₂]; simp only [callCount_append]; omega

private theorem callCount_pos_of_any {vs : List VisEntry}
    (h : vs.any (fun v => v.kind == .recv || v.kind == .pt) = true) : 1 ≤ callCount vs :=
  let ⟨_, hv, hk⟩ := List.any_eq_true.mp h; List.length_pos_of_mem (List.mem_filter.mpr ⟨hv, hk⟩)

private theorem callCount_pos_of_nonLeak_mem_vis {m : Move} {tr : ExecTrace}
    (hs : m.isSetup = false) (ha : m.LogsSessionCompletion tr) {v : VisEntry}
    (hv : v ∈ m.vis tr) (hnl : v.kind ≠ .leak) : 1 ≤ callCount (m.vis tr) := by
  rw [xpl_vis_eq] at hv
  rcases List.mem_append.mp hv with hown | hexp
  · cases hhd : xpl_ownVis m tr with | nil => rw [hhd] at hown; cases hown | cons w ws =>
      have hwk := XplSteps.xpl_ownVis_head_kind hs ha w (by rw [hhd]; rfl)
      refine callCount_pos_of_any (List.any_eq_true.mpr ⟨w, by rw [xpl_vis_eq, hhd]; exact .head _, ?_⟩)
      rcases hwk with hk | hk <;> rw [hk] <;> rfl
  · exact absurd (xpl_exposures_kind hexp) hnl

private theorem callStarts_cons_start_length {e : MachineEvent} {rest : List MachineEvent}
    (he : eventKind e = .recv ∨ eventKind e = .pt)
    (h : ∀ ev ∈ rest, eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt) :
    (callStarts (e :: rest)).length = 1 := by
  have hpos : (eventKind e == .recv || eventKind e == .pt) = true := by rcases he with h | h <;> simp [h]
  have hnil : callStarts rest = [] := List.filter_eq_nil_iff.mpr fun ev hev => by
    obtain ⟨h1, h2⟩ := h ev hev; cases hk : eventKind ev <;> simp_all
  change (List.filter _ (e :: rest)).length = 1
  simp only [List.filter_cons, hpos, ↓reduceIte]; change (e :: callStarts rest).length = 1; rw [hnil]; rfl

private theorem suffix_callCount_eq_of_one_call {τ_pre : List MachineEvent}
    {ms_pre δ : List Move} {j : Nat} {m : Move}
    (hF_pre : List.Forall₂ (EventMatchesEntry interp r S g₁) τ_pre (runVis r ms_pre))
    (hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1) (hj : δ[j]? = some m)
    (hpos : 1 ≤ callCount (m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1)) :
    callCount (runVis r (ms_pre ++ δ.take j)) = (callStarts τ_pre).length := by
  have hcc_eq := congrArg callCount (runMoves_decomp_at hj (tr := runTraceMoves r ms_pre))
  simp only [callCount_append] at hcc_eq
  rw [CREF.runVis_append, callCount_append, show callCount (runMoves (δ.take j) (runTraceMoves r ms_pre)).2 = 0 by omega,
    Nat.add_zero]
  exact callCount_eq_callStarts_length hF_pre

private theorem delta_move_anchored {ms_pre δ : List Move} (hrun : ModelRun r (ms_pre ++ δ))
    {j : Nat} {m : Move} (hj : δ[j]? = some m) :
    m.isSetup = false ∧ m.LogsSessionCompletion (runMoves (δ.take j) (runTraceMoves r ms_pre)).1 := by
  obtain ⟨_, hns, ⟨_, hanc, _⟩, -⟩ := hrun
  rw [show ms_pre ++ δ = (ms_pre ++ δ.take j) ++ (m :: δ.drop (j + 1)) by
    rw [List.append_assoc, ← drop_eq_cons_of_getElem? hj, List.take_append_drop]] at hanc
  have hanc_m := (xpl_movesAnchored_append_right (ms_pre ++ δ.take j) (m :: δ.drop (j + 1)) (setupTrace r) hanc).1
  rw [← xpl_runTrace_eq, CREF.runTrace_append] at hanc_m
  exact ⟨hns m (List.mem_append_right _ (List.mem_of_getElem? hj)), hanc_m⟩

private theorem runMoves_eq_vis_of_one_call_no_leak {ms_pre δ : List Move}
    (hrun : ModelRun r (ms_pre ++ δ)) (hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1)
    (hnoleak : ∀ v ∈ (runMoves δ (runTraceMoves r ms_pre)).2, v.kind ≠ .leak)
    {j : Nat} {m : Move} (hj : δ[j]? = some m)
    (hpos : 1 ≤ callCount (m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1)) :
    (runMoves δ (runTraceMoves r ms_pre)).2 =
      m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1 := by
  set tr_pre := runTraceMoves r ms_pre
  change callCount (runMoves δ tr_pre).2 = 1 at hcc1
  have hmem_only : ∀ v ∈ (runMoves δ tr_pre).2,
      ∀ j' m', δ[j']? = some m' → v ∈ m'.vis (runMoves (δ.take j') tr_pre).1 → j' = j := by
    intro v hv j' m' hj' hv'
    obtain ⟨hs', ha'⟩ := delta_move_anchored hrun hj'
    have hpos' : 1 ≤ callCount (m'.vis (runMoves (δ.take j') tr_pre).1) :=
      callCount_pos_of_nonLeak_mem_vis hs' ha' hv' (hnoleak v hv)
    rcases Nat.lt_trichotomy j' j with hlt | rfl | hgt
    · have := callCount_two_lt_le tr_pre hlt hj' hj; omega
    · rfl
    · have := callCount_two_lt_le tr_pre hgt hj hj'; omega
  have hdecomp := runMoves_decomp_at hj (tr := tr_pre); dsimp only at hdecomp
  have hL1 : (runMoves (δ.take j) tr_pre).2 = [] := by
    cases h1 : (runMoves (δ.take j) tr_pre).2 with | nil => rfl | cons v _ =>
      obtain ⟨j', m', hj'_take, hv'⟩ := mem_runMoves_iff.mp (by rw [h1]; exact .head _)
      have hj'_lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj'_take).1 (List.length_take_le j δ)
      have hj' : δ[j']? = some m' := by rwa [List.getElem?_take_of_lt hj'_lt] at hj'_take
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hj'_lt)] at hv'
      have := hmem_only v (by rw [hdecomp, h1]; simp) j' m' hj' hv'; omega
  have hL2 : (runMoves (δ.drop (j + 1)) (m.next (runMoves (δ.take j) tr_pre).1)).2 = [] := by
    cases h2 : (runMoves (δ.drop (j + 1)) (m.next (runMoves (δ.take j) tr_pre).1)).2 with | nil => rfl | cons v _ =>
      obtain ⟨d, m', hd_drop, hv'⟩ := mem_runMoves_iff.mp (by rw [h2]; exact .head _)
      have hj' : δ[j + 1 + d]? = some m' := by rwa [List.getElem?_drop] at hd_drop
      rw [show (runMoves ((δ.drop (j + 1)).take d) (m.next (runMoves (δ.take j) tr_pre).1)).1 =
          (runMoves (δ.take (j + 1 + d)) tr_pre).1 by
        rw [take_split_at (d := d) hj, TR.runMoves_append, runMoves_cons_fst]] at hv'
      have := hmem_only v (by rw [hdecomp, h2]; simp) (j + 1 + d) m' hj' hv'; omega
  rw [hdecomp, hL1, hL2, List.nil_append, List.append_nil]

private theorem recv_block_vis_match {ms_pre δ : List Move} {j : Nat} {m : Move}
    {w : HwBytes} {rest : List MachineEvent} (hrun : ModelRun r (ms_pre ++ δ))
    (hF_blk : List.Forall₂ (EventMatchesEntry interp r S g₁) (.recv w :: rest)
      (runMoves δ (runTraceMoves r ms_pre)).2)
    (hrest : ∀ e ∈ rest, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak)
    (hj : δ[j]? = some m)
    (hpos : 1 ≤ callCount (m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1)) :
    callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1 ∧
      List.Forall₂ (EventMatchesEntry interp r S g₁) (.recv w :: rest)
        (m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1) := by
  have hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1 := by
    rw [callCount_eq_callStarts_length hF_blk]
    exact callStarts_cons_start_length (Or.inl rfl) (fun e he => ⟨(hrest e he).1, (hrest e he).2.1⟩)
  have hnoleak : ∀ v ∈ (runMoves δ (runTraceMoves r ms_pre)).2, v.kind ≠ .leak := fun v hv => by
    obtain ⟨e, he, hme⟩ := xpl_forall₂_mem_right hF_blk v hv; rw [← hme.1]
    rcases List.mem_cons.mp he with rfl | hr
    · nofun
    · exact (hrest e hr).2.2
  exact ⟨hcc1, by rwa [← runMoves_eq_vis_of_one_call_no_leak hrun hcc1 hnoleak hj hpos]⟩

/-! ## 34-Draw `session_initiate` Shape -/

private theorem init34_aliceStart_shape {ms_all : List Move} {i : Nat} {m : Move}
    {tr : ExecTrace} {blob : HwBytes} {ds : List HwBytes}
    (hi : ms_all[i]? = some m) (_htr : tr = runTraceMoves r (ms_all.take i))
    (hof : OutcomeFaithful r ok ms_all) (hok : ok (callCount (runVis r (ms_all.take i))) = true)
    (hds_len : ds.length = 34) (hF_m : List.Forall₂ (EventMatchesEntry interp r S g₁)
      (.recv blob :: ds.map MachineEvent.rng) (m.vis tr)) :
    (eventIdx isAliceDone tr (m.next tr)).isSome = true ∧
      ∃ (bh : _root_.DY.Libsignal.PQXDH.BundleHandles), m.vis tr =
        (⟨.recv, received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
            .bundle, none⟩ : VisEntry) ::
          (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
            [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  have hlen_vis : (m.vis tr).length = 35 := by simpa [hds_len] using hF_m.length_eq.symm
  obtain ⟨v₀, hv₀, hm₀⟩ := xpl_forall₂_mem_left hF_m (.recv blob) (.head _)
  have hrk := xpl_recvHeadKind m tr hv₀ hm₀.1.symm
  cases m with
  | reject draws =>
    have hfalse := (hof i (.reject draws) hi).1 draws rfl; rw [hok] at hfalse; cases hfalse
  | bobStart b a kh r' mh pq sp sh =>
    have := vis_length_le_three_of_bob_or_dec tr (.bobStart b a kh r' mh pq sp sh)
      (Or.inl ⟨b, a, kh, r', mh, pq, sp, sh, rfl⟩); omega
  | decrypt me si mi pq sp w =>
    have := vis_length_le_three_of_bob_or_dec tr (.decrypt me si mi pq sp w)
      (Or.inr (Or.inl ⟨me, si, mi, pq, sp, w, rfl⟩)); omega
  | decryptSkipped me si mi k pq sp w =>
    have := vis_length_le_three_of_bob_or_dec tr (.decryptSkipped me si mi k pq sp w)
      (Or.inr (Or.inr ⟨me, si, mi, k, pq, sp, w, rfl⟩)); omega
  | aliceStart a b idIdx regIdx bh shown =>
    have hexp : exposures tr ((Move.aliceStart a b idIdx regIdx bh shown).next tr) = [] :=
      exposures_nil_of_not_leakKind rfl (fun hc => nomatch hc)
    rcases Symbolic.Swarm.CREF.aliceStart_next_cases a b idIdx regIdx bh shown tr with
      h0 | h1 | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho⟩
    · dsimp only [Move.vis] at hlen_vis; rw [hexp, List.append_nil, h0] at hlen_vis
      have : ((aliceVis tr tr bh).take shown).length ≤ (aliceVis tr tr bh).length := by
        simp only [List.length_take]; exact Nat.min_le_right _ _
      have : (aliceVis tr tr bh).length = 1 := by simp [aliceVis, aliceDraws, newRandoms, newIndices]
      omega
    · dsimp only [Move.vis] at hlen_vis; rw [hexp, List.append_nil, h1] at hlen_vis
      let tr1 := tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)
      have hnr_le : (newRandoms tr tr1).length ≤ 1 := by
        unfold newRandoms newIndices
        rw [show tr1.length = tr.length + 1 by simp only [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2],
          Nat.add_sub_cancel_left]
        exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
      have had_le : (aliceDraws (eventIdx isAliceDone tr tr1) ((newRandoms tr tr1).map (·.1))).length ≤ 1 := by
        rcases hL : (newRandoms tr tr1).map (·.1) with _ | ⟨_, _ | ⟨_, _⟩⟩
        · rw [hL]; simp [aliceDraws]
        · rw [hL]; simp [aliceDraws]
        · have := congrArg List.length hL; simp at this; omega
      have htake_le : ((aliceVis tr tr1 bh).take shown).length ≤ (aliceVis tr tr1 bh).length := by
        simp only [List.length_take]; exact Nat.min_le_right _ _
      change ((aliceVis tr tr1 bh).take shown).length = 35 at hlen_vis
      unfold aliceVis at hlen_vis htake_le; simp only [List.length_cons] at htake_le; omega
    · have hshown : 35 ≤ shown := by
        dsimp only [Move.vis] at hlen_vis; rw [hexp, List.append_nil, List.length_take] at hlen_vis; omega
      refine ⟨by rw [ho, eventIdx_isAliceDone_aliceStartTrOfOut]; rfl, bh, ?_⟩
      dsimp only [Move.vis]
      rw [hexp, List.append_nil, List.take_of_length_le (Nat.le_trans (IniPure.ini_aliceVis_length_le_35 tr _ bh) hshown)]
      unfold aliceVis; rw [ho, newRandoms_aliceStartTrOfOut, eventIdx_isAliceDone_aliceStartTrOfOut]; rfl
  | _ => exact False.elim hrk

private theorem quiet_of_fail_block {ms₀ δ : List Move} {τ_pre : List MachineEvent}
    {e : MachineEvent} {ds : List HwBytes} (he : eventKind e = .recv ∨ eventKind e = .pt)
    (hB : XplBlock interp r S who g ms₀ δ τ_pre (e :: ds.map MachineEvent.rng))
    (hof : OutcomeFaithful r ok (ms₀ ++ δ)) (hok : ok (callStarts τ_pre).length = false) :
    MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ := by
  let blk' : List MachineEvent := e :: ds.map MachineEvent.rng
  have hhead : ∀ x ∈ blk'.head?, eventKind x = .recv ∨ eventKind x = .pt := fun x hx => by
    simp only [blk', List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx; exact he
  have htail : ∀ x ∈ blk'.tail, eventKind x ≠ .recv ∧ eventKind x ≠ .pt ∧ eventKind x ≠ .leak :=
    fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, ha, hm⟩, hpost⟩ := xpl_oneMove hB hhead (List.cons_ne_nil _ _) htail
  refine (movesFrom_append _ pre (m :: post) _).2
    ⟨movesFrom_mono (fun _ _ h => h.2) _ _ hpre, ?_, movesFrom_mono (fun _ _ h => h.2) _ _ hpost⟩
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm (List.head?_cons ..)
  rcases he with he_recv | he_pt
  · have hrk : RecvHeadKind m := xpl_recvHeadKind m _ hv (hvk.trans he_recv)
    have hnoacc : ∀ w ∈ m.vis (runMoves pre (runTraceMoves r ms₀)).1, w.kind ≠ .accept := fun w hw => by
      obtain ⟨x, hx, hxw⟩ := xpl_forall₂_mem_right hm w hw; rw [xpl_kind_of_matches hxw]
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [he_recv]; decide
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'; simp [eventKind]
    have hnot_done : ¬ IniPure.LogsAliceDone (runMoves pre (runTraceMoves r ms₀)).1 m := fun hdone => by
      have hof' : OutcomeFaithful r ok ((ms₀ ++ pre) ++ m :: post) := by simpa [List.append_assoc] using hof
      have hstep := (hof' (ms₀ ++ pre).length m (by simp)).2
      rw [List.take_left, TR.runTrace_append, CREF.runVis_append,
        IniPure.ini_invisible_nil pre (runTraceMoves r ms₀) hpre, List.append_nil,
        callCount_eq_callStarts_length hB.pre.2.2.2.2.2] at hstep
      have htrue := hstep hdone; rw [hok] at htrue; cases htrue
    cases m with
    | aliceStart => exact IniPure.noSessionEffect_aliceStart_of_not_logsAliceDone hnot_done
    | bobStart | decrypt | decryptSkipped | reject => exact noSessionEffect_of_no_accept trivial ha hnoacc
    | _ => exact False.elim hrk
  · have hsk : SendKind m := by
      have hvk_pt : v.kind = .pt := hvk.trans he_pt
      rcases xpl_vis_kind m _ hv with h | ⟨h, _⟩ | ⟨_, h⟩
      · rw [hvk_pt] at h; cases h
      · exact h
      · rw [hvk_pt] at h; rcases h with h | h | h <;> cases h
    refine SndPure.noSessionEffect_of_no_send hsk ha fun w hw hwk => ?_
    obtain ⟨x, hx, hxw⟩ := xpl_forall₂_mem_right hm w hw
    have hxk : eventKind x = .send := (xpl_kind_of_matches hxw).symm.trans hwk
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [he_pt] at hxk; cases hxk
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'; cases hxk

end Helpers

/-! ## `GoodStepCut` Lift (`outcomeFaithfulCli_of_goodExit0Cut`) -/

/-- Lifts `Clean` on `τ_pre ++ blk_hw` to `ExplainsCli` on `σ_pre ++ blk_cli` across a single
`GoodStepCut` block. -/
theorem outcomeFaithfulCli_of_goodExit0Cut
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {σ_pre τ_pre blk_cli blk_hw : List MachineEvent}
    {g₀ g₁ : Ghost} {ms₀ ms_pre δ : List Move}
    (hex₀ : ExplainsCli interp r S who ok σ_pre τ_pre g₀ ms₀)
    (hsplit_blk : CoinSplit blk_cli blk_hw)
    (hcut : GoodStepCut ok (callStarts τ_pre).length blk_hw)
    (hms_pre : ms_pre = ms₀ ∨ ms_pre = Sanitize.sanitizeMoves (setupTrace r) ms₀)
    (hg_eq : ∀ ts < (runTraceMoves r ms₀).length, ∀ sz, g₁.σ ts sz = g₀.σ ts sz)
    (hclean : Clean interp r S who ok g₁ (ms_pre ++ δ) (τ_pre ++ blk_hw)) :
    ExplainsCli interp r S who ok (σ_pre ++ blk_cli) (τ_pre ++ blk_hw) g₁ (ms_pre ++ δ) ∧
      ¬ ReadCollision interp r S g₁ (ms_pre ++ δ) (τ_pre ++ blk_hw) := by
  obtain ⟨hsplit₀, hmp₀, ⟨_, hof_cli₀⟩, hrng₀⟩ := hex₀
  obtain ⟨⟨hmp₁, hof₁⟩, hnrc₁⟩ := hclean
  have hrun₁ : ModelRun r (ms_pre ++ δ) := hmp₁.2.1
  have hvis_pre_eq : runVis r ms_pre = runVis r ms₀ :=
    hms_pre.elim (fun h => h ▸ rfl) (fun h => h ▸ Sanitize.runVis_sanitizeMoves r ms₀)
  obtain ⟨hF_pre, hF_blk⟩ := xpl_forall₂_append_split
    (by rw [hvis_pre_eq]; exact hmp₀.2.2.2.2.2.length_eq) (CREF.runVis_append .. ▸ hmp₁.2.2.2.2.2)
  have h_recAcc_rest : ∀ {mid : List MachineEvent} {out_ev : MachineEvent},
      (mid = [] ∨ ∃ coins, mid = [.rng coins] ∧ coins.length = 32) → eventKind out_ev = .accept →
      ∀ e ∈ mid ++ [out_ev], eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro mid out_ev hmid hout e he
    rcases List.mem_append.mp he with hm | ho
    · rcases hmid with rfl | ⟨_, rfl, _⟩; · cases hm
      rcases List.mem_singleton.mp hm with rfl; exact ⟨nofun, nofun, nofun⟩
    · rcases List.mem_singleton.mp ho with rfl; rw [hout]; exact ⟨nofun, nofun, nofun⟩
  have h_init_rest : ∀ {ds : List HwBytes},
      ∀ e ∈ ds.map MachineEvent.rng, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak :=
    fun _ he => let ⟨_, _, h⟩ := List.mem_map.mp he; h ▸ ⟨nofun, nofun, nofun⟩
  have hsuf : ∀ {i : Nat} {m : Move}, ¬ i < ms_pre.length → (ms_pre ++ δ)[i]? = some m →
      ∃ j, δ[j]? = some m ∧ (ms_pre ++ δ).take i = ms_pre ++ δ.take j ∧
        runTraceMoves r ((ms_pre ++ δ).take i) = (runMoves (δ.take j) (runTraceMoves r ms_pre)).1 := by
    intro i m hi_lt hi
    have htake : (ms_pre ++ δ).take i = ms_pre ++ δ.take (i - ms_pre.length) := by
      rw [show i = ms_pre.length + (i - ms_pre.length) by omega, List.take_append,
        List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact ⟨i - ms_pre.length, by rwa [List.getElem?_append_right (Nat.le_of_not_lt hi_lt)] at hi, htake,
      by rw [htake, CREF.runTrace_append]⟩
  refine ⟨⟨S1.coinSplit_append hsplit₀ hsplit_blk, hmp₁, ⟨hof₁, ?_⟩, ?_⟩, hnrc₁⟩
  · intro i m hi; dsimp only; intro hv_any hok
    by_cases hi_lt : i < ms_pre.length
    · have htake_eq := List.take_append_of_le_length (l₂ := δ) (Nat.le_of_lt hi_lt)
      obtain ⟨m₀, hm₀, htr_eq, hvis_eq, hm_vis, hm_next⟩ :=
        prefix_move_reduce hms_pre (by rwa [List.getElem?_append_left hi_lt] at hi)
      rw [htake_eq, htr_eq, hm_vis] at hv_any ⊢; rw [hm_next]; rw [htake_eq, hvis_eq] at hok
      exact hof_cli₀ i m₀ hm₀ hv_any hok
    · obtain ⟨j, hj, htake_eq, htr_j⟩ := hsuf hi_lt hi; rw [htr_j] at hv_any
      have hpos := callCount_pos_of_any hv_any
      cases hcut with
      | leaks hleaks =>
        exfalso; obtain ⟨v, hv, hk⟩ := List.any_eq_true.mp hv_any
        obtain ⟨e, he, hme⟩ := xpl_forall₂_mem_right hF_blk v (mem_runMoves_iff.mpr ⟨j, m, hj, hv⟩)
        obtain ⟨_, rfl⟩ := hleaks e he; rw [hme.1.symm] at hk; cases hk
      | callRecvFail hok_false =>
        have hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1 :=
          callCount_eq_callStarts_length hF_blk ▸ callStarts_cons_start_length (Or.inl rfl) (fun _ h => nomatch h)
        rw [htake_eq, suffix_callCount_eq_of_one_call hF_pre hcc1 hj hpos, hok_false] at hok; cases hok
      | callSendFail hmid hok_false =>
        have hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1 :=
          callCount_eq_callStarts_length hF_blk ▸ callStarts_cons_start_length (Or.inr rfl) hmid
        rw [htake_eq, suffix_callCount_eq_of_one_call hF_pre hcc1 hj hpos, hok_false] at hok; cases hok
      | @callSendOk pt mid out_ev hmid hout _ =>
        have hcc1 : callCount (runMoves δ (runTraceMoves r ms_pre)).2 = 1 := by
          rw [callCount_eq_callStarts_length hF_blk]
          exact callStarts_cons_start_length (Or.inr rfl) fun ev hev =>
            (List.mem_append.mp hev).elim (hmid ev) fun ho => by
              rcases List.mem_singleton.mp ho with rfl; rw [hout]; decide
        obtain ⟨v_out, hv_out_all, hm_out⟩ := xpl_forall₂_mem_left hF_blk out_ev (List.mem_append_right _ (.head _))
        have hv_out_kind : v_out.kind = .send := hm_out.1.symm.trans hout
        obtain ⟨j', m', hj', hv_out_m'⟩ := mem_runMoves_iff.mp hv_out_all
        obtain ⟨hs', ha'⟩ := delta_move_anchored hrun₁ hj'
        have hpos' := callCount_pos_of_nonLeak_mem_vis hs' ha' hv_out_m' (by rw [hv_out_kind]; decide)
        have hjj : j' = j := by
          rcases Nat.lt_trichotomy j' j with hlt | rfl | hgt
          · have := callCount_two_lt_le (runTraceMoves r ms_pre) hlt hj' hj; omega
          · rfl
          · have := callCount_two_lt_le (runTraceMoves r ms_pre) hgt hj hj'; omega
        subst hjj; cases Option.some.inj (hj'.symm.trans hj); rw [htr_j]
        exact Or.inl (List.any_eq_true.mpr ⟨v_out, hv_out_m', by rw [hv_out_kind]; rfl⟩)
      | @callRecvAccept w mid out_ev hmid hout _ =>
        obtain ⟨_, hF_m⟩ := recv_block_vis_match hrun₁ hF_blk (h_recAcc_rest hmid hout) hj hpos
        obtain ⟨v_out, hv_out, hm_out⟩ :=
          xpl_forall₂_mem_left hF_m out_ev (List.mem_cons_of_mem _ (List.mem_append_right _ (.head _)))
        rw [htr_j]; exact Or.inl (List.any_eq_true.mpr ⟨v_out, hv_out, by rw [hm_out.1.symm.trans hout]; rfl⟩)
      | @callInit34 blob ds hds_len _ _ _ =>
        obtain ⟨_, hF_m⟩ := recv_block_vis_match hrun₁ hF_blk h_init_rest hj hpos
        rw [← htr_j] at hF_m; exact Or.inr (init34_aliceStart_shape hi rfl hof₁ hok hds_len hF_m).1
  · unfold RngLengthsFaithfulCli
    intro i m hi; dsimp only; intro hv_recv v t hv hk hl ht
    by_cases hi_lt : i < ms_pre.length
    · have htake_eq := List.take_append_of_le_length (l₂ := δ) (Nat.le_of_lt hi_lt)
      obtain ⟨m₀, hm₀, htr_eq, _, hm_vis, _⟩ :=
        prefix_move_reduce hms_pre (by rwa [List.getElem?_append_left hi_lt] at hi)
      rw [htake_eq, htr_eq, hm_vis] at hv_recv hv
      have hlen₀ := hrng₀ i m₀ hm₀ hv_recv v t hv hk hl ht
      obtain ⟨ts, sz, hts_lt, rfl⟩ := single_rng_mem_vis_randTerm_lt hv hk hl ht
      have hts_all := Nat.lt_of_lt_of_le hts_lt (runTrace_next_take_le hm₀)
      rw [gamma_randTerm] at hlen₀ ⊢
      by_cases hsz : sz = 0 <;> simp [hsz] at hlen₀ ⊢; rw [hg_eq ts hts_all sz]; exact hlen₀
    · obtain ⟨j, hj, htake_eq, htr_j⟩ := hsuf hi_lt hi; rw [htr_j] at hv_recv hv
      have hpos : 1 ≤ callCount (m.vis (runMoves (δ.take j) (runTraceMoves r ms_pre)).1) :=
        let ⟨v₀, hv₀, hk₀⟩ := List.any_eq_true.mp hv_recv
        callCount_pos_of_any (List.any_eq_true.mpr ⟨v₀, hv₀, by rw [hk₀]; rfl⟩)
      have hno_recv : (∀ e ∈ blk_hw, eventKind e ≠ .recv) → False := fun hnr => by
        obtain ⟨v₀, hv₀, hk₀⟩ := List.any_eq_true.mp hv_recv
        obtain ⟨e, he, hme⟩ := xpl_forall₂_mem_right hF_blk v₀ (mem_runMoves_iff.mpr ⟨j, m, hj, hv₀⟩)
        exact hnr e he (hme.1.trans (beq_iff_eq.mp hk₀))
      cases hcut with
      | leaks hleaks =>
        exact (hno_recv fun e he => by obtain ⟨_, rfl⟩ := hleaks e he; simp [eventKind]).elim
      | callRecvFail _ =>
        obtain ⟨e, he, hme⟩ := xpl_forall₂_mem_right hF_blk v (mem_runMoves_iff.mpr ⟨j, m, hj, hv⟩)
        rcases List.mem_singleton.mp he with rfl; have := hme.1.symm; rw [hk] at this; cases this
      | callSendFail hmid _ =>
        exact (hno_recv fun e he => (List.mem_cons.mp he).elim (· ▸ by simp [eventKind]) fun hm => (hmid e hm).1).elim
      | callSendOk hmid hout _ =>
        refine (hno_recv fun e he => (List.mem_append.mp he).elim
          (fun he1 => (List.mem_cons.mp he1).elim (· ▸ by simp [eventKind]) fun hm => (hmid e hm).1)
          (fun he2 => by rcases List.mem_singleton.mp he2 with rfl; rw [hout]; decide)).elim
      | @callRecvAccept w mid out_ev hmid hout _ =>
        obtain ⟨_, hF_m⟩ := recv_block_vis_match hrun₁ hF_blk (h_recAcc_rest hmid hout) hj hpos
        obtain ⟨e, he, hme⟩ := xpl_forall₂_mem_right hF_m v hv
        have hek : eventKind e = .rng := hme.1.trans hk
        rcases List.mem_cons.mp he with rfl | he12; · cases hek
        rcases List.mem_append.mp he12 with hm | ho
        · rcases hmid with rfl | ⟨_, rfl, hclen⟩; · cases hm
          rcases List.mem_singleton.mp hm with rfl; rw [gamma_length_of_rng_single_match hme hl ht]; exact hclen
        · rcases List.mem_singleton.mp ho with rfl; rw [hout] at hek; cases hek
      | @callInit34 blob ds hds_len hds0 hds33 hok_true =>
        obtain ⟨hcc1, hF_m⟩ := recv_block_vis_match hrun₁ hF_blk h_init_rest hj hpos
        have hok_i : ok (callCount (runVis r ((ms_pre ++ δ).take i))) = true := by
          rw [htake_eq, suffix_callCount_eq_of_one_call hF_pre hcc1 hj hpos]; exact hok_true
        obtain ⟨_, bh, hvis_m⟩ := init34_aliceStart_shape hi rfl hof₁ hok_i hds_len (by rwa [htr_j])
        rw [htr_j] at hvis_m; set tr_j := (runMoves (δ.take j) (runTraceMoves r ms_pre)).1
        rw [hvis_m] at hv
        rcases List.mem_cons.mp hv with rfl | hv_draws; · cases hk
        rcases List.mem_append.mp hv_draws with hv_left | hv_right
        · rcases List.mem_cons.mp hv_left with rfl | hkc
          · simp only [rngEntry, List.cons.injEq, and_true] at ht; subst ht
            obtain ⟨d0, hd0, hd0_len⟩ := Option.map_eq_some_iff.mp hds0
            rw [gamma_length_of_rng_single_match (forall2_getElem? hF_m (k := 1) (x := .rng d0)
              (by simp [hd0]) (by rw [hvis_m]; rfl)) rfl rfl]; exact hd0_len
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hkc; cases hl
        · rcases List.mem_singleton.mp hv_right with rfl
          simp only [rngEntry, List.cons.injEq, and_true] at ht; subst ht
          obtain ⟨d33, hd33, hd33_len⟩ := Option.map_eq_some_iff.mp hds33
          have hv34 : (m.vis tr_j)[34]? = some { rngEntry (randTerm (tr_j.length + 2) 32) with
              anchor := some (tr_j.length + 5) } := by
            rw [hvis_m]; rw [← List.cons_append, List.getElem?_append_right (by simp [kyberCoinEntries])]
            simp [kyberCoinEntries]
          rw [gamma_length_of_rng_single_match (forall2_getElem? hF_m (k := 34) (x := .rng d33)
            (by simp [hd33]) hv34) rfl rfl]; exact hd33_len

/-! ## Quiet-Failure Invariant Transfer (`bridgeB_quiet_fail`) -/

/-- Transfers `PureCRel ∧ COpkRelC` across any `CoinSplit` cut `blk'` of `[e, .rng coins]` on a
failed call (`ok (callStarts τ_pre).length = false`). -/
theorem bridgeB_quiet_fail {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes} {opkUsed : Bool}
    {τ_pre blk' : List MachineEvent} {e : MachineEvent} {coins : HwBytes}
    (_hwf : ProtocolSetupWF r) (he : eventKind e = .recv ∨ eventKind e = .pt)
    (hcs : CoinSplit [e, .rng coins] blk') (hok : ok (callStarts τ_pre).length = false)
    (hrel : PureCRel interp r S who ok records sent accepted τ_pre)
    (hopk : COpkRelC interp r S who ok opkUsed τ_pre) :
    PureCRel interp r S who ok records sent accepted (τ_pre ++ blk') ∧
      COpkRelC interp r S who ok opkUsed (τ_pre ++ blk') := by
  obtain ⟨ds, _, _, rfl⟩ := coinSplit_pair_rng_inv (by rcases he with h | h <;> simp [h]) hcs
  let blk : List MachineEvent := e :: ds.map MachineEvent.rng
  have hhead : ∀ x ∈ blk.head?, eventKind x = .recv ∨ eventKind x = .pt := fun x hx => by
    simp only [blk, List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx; exact he
  have hnosend : ∀ b, MachineEvent.send b ∉ blk := fun b hb => by
    rcases List.mem_cons.mp hb with h | hb'
    · subst h; rcases he with h | h <;> cases h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp hb'; cases h
  have hnoacc : ∀ x ∈ blk, eventKind x ≠ .accept := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases he with h | h <;> rw [h] <;> decide
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'; simp [eventKind]
  refine ⟨⟨hrel.oooAll, TR.sendsFit_append hrel.sendsFit fun b hb => absurd hb (hnosend b),
      hrel.bka, hrel.bkn, fun g ms hc => ?_⟩, cOpkRelC_of_no_accept' hopk id hhead hnoacc⟩
  have hmp := hc.matched
  obtain ⟨ms₀, δ, rfl, hpre_mp, hmatch⟩ := matchedPrefix_split hmp hhead (matchedPrefix_prefix_reachable hmp)
  have hB : XplBlock interp r S who g ms₀ δ τ_pre blk := ⟨hpre_mp, hmp.2.1, hmatch⟩
  have hq := quiet_of_fail_block he hB hc.1.2 hok
  have hsb_nil : TR.sentBodies blk = [] := List.filterMap_eq_nil_iff.mpr fun x hx => by
    cases x with | send b => exact absurd hx (hnosend b) | _ => rfl
  have hsent : TR.sentBodies (τ_pre ++ blk) = TR.sentBodies τ_pre := by
    rw [TR.sentBodies_append, hsb_nil, List.append_nil]
  obtain ⟨hat₀, hbks₀⟩ := hrel.clean g ms₀ (clean_prefix hpre_mp.2.2.2.2.2.length_eq hc)
  exact ⟨pureCRelAt_quiet hB hq hsent hat₀, bks_quiet hq hbks₀⟩

/-! ## Initialization, Session Clear, and Leak Stepping (`init_clear_leak`) -/

private def zAnyPure : TR.PureTRSlots :=
  { canon := fun _ _ => True, recvSim := fun _ _ => True, tok := fun _ => True }

private theorem single_leak_clean_snoc {interp : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant}
    {ok : Nat → Bool} {t_clean : CliTurn} {accepted : List HwBytes}
    {g₀ : Ghost} {ms₀ : List Move} {τ_acc : List MachineEvent} {k : HwBytes}
    (hc₀ : Clean interp r S who ok g₀ ms₀ τ_acc)
    (hrel₀ : PureCRel interp r S who ok (t_clean.leakRecords r) t_clean.sent accepted τ_acc)
    (hopk₀ : COpkRelC interp r S who ok (t_clean.opkUsed r) τ_acc) (hk : KeyInDirsV1 r t_clean k) :
    ∃ m, Clean interp r S who ok g₀ (ms₀ ++ [m]) (τ_acc ++ [.leak k]) := by
  have hk' := (leakableSecret_pureStripPrev_iff r (t_clean.leakRecords r) (t_clean.opkUsed r) k).mp hk
  have hrecInv := trRecordStateInv_pureStripPrev (Z := zAnyPure) (fun _ _ => trivial) (hrel₀.recs hc₀)
  have hnocs : ∀ ev ∈ ([MachineEvent.leak k] : List MachineEvent),
      eventKind ev ≠ .recv ∧ eventKind ev ≠ .pt := fun ev hev => by rw [List.mem_singleton.mp hev]; simp [eventKind]
  have mkLeak : ∀ (m : Move) (t : _root_.DY.Bytes), LeakKind m → ModelRun r (ms₀ ++ [m]) →
      m.vis (runTraceMoves r ms₀) = [⟨.leak, [t], .leakRecord, some (runTraceMoves r ms₀).length⟩] →
      EventMatchesEntry interp r S g₀ (.leak k)
        ⟨.leak, [t], .leakRecord, some (runTraceMoves r ms₀).length⟩ →
      ∃ m', Clean interp r S who ok g₀ (ms₀ ++ [m']) (τ_acc ++ [.leak k]) := fun m t hlk hmr hvis hme =>
    ⟨m, clean_snoc_leakKind hc₀ hlk <| TR.matchedPrefix_snoc_env hc₀.1.1 hmr
      (by cases m <;> cases hlk <;> rfl) (by cases m <;> cases hlk <;> rfl) hnocs
      (by rw [hvis]; intro _ hv; rw [List.mem_singleton.mp hv]; rintro ⟨⟩) (by rw [hvis]; exact .cons hme .nil)⟩
  rcases TR.leakableSecret_cases hk' with hs | ⟨p, rec_env, hpb, hkey_env⟩
  · obtain ⟨m, hm, hmp', _⟩ := TR.setupLeak_step hwf.1 hc₀.1.1 hs (fun hw hu => hopk₀.apply hw hu hc₀)
    exact ⟨m, clean_snoc_leakKind hc₀ (by cases m <;> cases hm <;> trivial) hmp'⟩
  · obtain ⟨_, rec, st, stateIdx, heq_bytes, hget, hcurr, hsr, hkeys, _, _, hnd⟩ :=
      hrecInv p (recordBytes rec_env) hpb
    have hrk_eq : rec.current.rootKey = gamma interp S g₀ st.rk := by
      simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using congrArg SessionRec.rootKey hsr.2
    have hsc_eq : rec.current.senderChain = (TR.sessionOf interp (gamma interp S g₀) st).senderChain := by
      simpa [TR.eraseSkipped, TR.eraseUnmodelled] using congrArg SessionRec.senderChain hsr.2
    have hrc_eq : rec.current.receiverChains.map (fun c => { c with messageKeys := [] }) =
        (TR.sessionOf interp (gamma interp S g₀) st).receiverChains := by
      simpa [TR.eraseSkipped, TR.eraseUnmodelled] using congrArg SessionRec.receiverChains hsr.2
    have hpq_eq : rec.current.pqRatchetState = gamma interp S g₀ st.spqr := by
      simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using congrArg SessionRec.pqRatchetState hsr.2
    rcases TR.keyInRecord_of_recordBytes_eq heq_bytes hkey_env with rfl | ⟨sc, hsc, rfl | ⟨ck, hck, rfl⟩⟩ |
        ⟨rc, hrc, ⟨hne, _⟩ | ⟨ck, hck, rfl⟩ | ⟨mk, hmk, rfl⟩⟩ | rfl
    · exact mkLeak (.exposeKey p stateIdx .rk) st.rk trivial
        (TR.modelRun_snoc_exposeKey r ms₀ p stateIdx .rk hc₀.1.1.2.1 hcurr)
        (TR.visOf_exposeKey_rk hget) ⟨rfl, _, rfl, .inl hrk_eq⟩
    · rw [hsc_eq] at hsc; dsimp only [TR.sessionOf] at hsc; injection hsc with hsc'; subst hsc'
      exact mkLeak (.exposeKey p stateIdx .dhs) st.dhs trivial
        (TR.modelRun_snoc_exposeKey r ms₀ p stateIdx .dhs hc₀.1.1.2.1 hcurr)
        (TR.visOf_exposeKey_dhs hget) ⟨rfl, _, rfl, .inr rfl⟩
    · rw [hsc_eq] at hsc; dsimp only [TR.sessionOf] at hsc; injection hsc with hsc'; subst hsc'
      dsimp only at hck; injection hck with hck'; subst hck'
      exact mkLeak (.exposeKey p stateIdx .cks) st.cks trivial
        (TR.modelRun_snoc_exposeKey r ms₀ p stateIdx .cks hc₀.1.1.2.1 hcurr)
        (TR.visOf_exposeKey_cks hget) ⟨rfl, _, rfl, .inl rfl⟩
    · obtain ⟨_, _, hc₀_eq⟩ := List.mem_map.mp (show { rc with messageKeys := [] } ∈ _ from
        hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩)
      exact absurd (congrArg ChainRec.senderRatchetKeyPrivate hc₀_eq).symm hne
    · obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := List.mem_map.mp (show { rc with messageKeys := [] } ∈ _ from
        hrc_eq ▸ List.mem_map.mpr ⟨rc, hrc, rfl⟩)
      rw [(congrArg ChainRec.chainKey hc₀_eq).symm] at hck; injection hck with hck'; subst hck'
      have hmap_srk : st.recv.map (fun c => TR.serializedKey (gamma interp S g₀ c.ratchetKey)) =
          rec.current.receiverChains.map ChainRec.senderRatchetKey := by
        have h1 := congrArg (List.map ChainRec.senderRatchetKey) hrc_eq.symm
        rw [List.map_map] at h1; dsimp only [TR.sessionOf] at h1; rwa [List.map_map] at h1
      have hfind : _root_.DY.Libsignal.TripleRatchet.findRecvChain st.recv c₀.ratchetKey = some c₀ :=
        _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.find?_eq_some_of_mem_nodup
          (fun c => TR.serializedKey (gamma interp S g₀ c.ratchetKey))
          (hmap_srk ▸ hnd.1) hc₀_mem (·.ratchetKey == c₀.ratchetKey) (beq_self_eq_true _)
          (fun _ hy => by rw [beq_iff_eq.mp hy])
      exact mkLeak (.exposeKey p stateIdx (.ckr c₀.ratchetKey)) c₀.chainKey trivial
        (TR.modelRun_snoc_exposeKey r ms₀ p stateIdx (.ckr c₀.ratchetKey) hc₀.1.1.2.1 hcurr)
        (TR.visOf_exposeKey_ckr hget hfind) ⟨rfl, _, rfl, .inl rfl⟩
    · obtain ⟨_, _, _, skIdx, seed, hlog, _, hru, hgam, _⟩ := hkeys rc hrc mk hmk
      rw [DY.Trace.EventLoggedAt_eq_1] at hlog
      exact mkLeak (.exposeSkipped skIdx) seed trivial
        (TR.modelRun_snoc_exposeSkipped r ms₀ skIdx hc₀.1.1.2.1)
        (TR.visOf_exposeSkipped hlog hru) ⟨rfl, _, rfl, .inl hgam.symm⟩
    · exact mkLeak (.exposeSpqr p stateIdx) st.spqr trivial
        (TR.modelRun_snoc_exposeSpqr r ms₀ p stateIdx hc₀.1.1.2.1 hcurr)
        (TR.visOf_exposeSpqr hget) ⟨rfl, _, rfl, .inl hpq_eq⟩

private theorem cliLiveAtCli_leak_single {interp' : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {t_clean : CliTurn} {accepted : List HwBytes} {σ_acc : List MachineEvent} {k : HwBytes}
    (hk : KeyInDirsV1 r t_clean k) (hlive : CliLiveAtCli interp' r S who ok t_clean accepted σ_acc) :
    CliLiveAtCli interp' r S who ok t_clean accepted (σ_acc ++ [.leak k]) := by
  have hleaks1 : ∀ e ∈ ([MachineEvent.leak k] : List MachineEvent),
      ∃ k', KeyInDirsV1 r t_clean k' ∧ e = .leak k' := fun _ he => ⟨k, hk, List.mem_singleton.mp he⟩
  refine
    { noAdjRng := noAdjRng_append_of_head_nonRng hlive.noAdjRng trivial
        (fun _ hy => by simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; simp [eventKind])
      witness := ?_
      cutRel := fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_ }
  · obtain ⟨τ_acc, g₀, ms₀, hex₀, hnrc₀⟩ := hlive.witness
    obtain ⟨_, hrel₀, hopk₀⟩ := hlive.cliLiveAt_of_cut ⟨g₀, ms₀, hex₀, hnrc₀⟩
    obtain ⟨m, hc₁⟩ := single_leak_clean_snoc hwf (explainsCli_toClean hex₀ hnrc₀) hrel₀ hopk₀ hk
    obtain ⟨hex₁, hnrc₁⟩ := outcomeFaithfulCli_of_goodExit0Cut hex₀
      (coinSplit_leaks (fun _ he => ⟨k, List.mem_singleton.mp he⟩))
      (GoodStepCut.leaks (fun _ he => ⟨k, List.mem_singleton.mp he⟩)) (Or.inl rfl) (fun _ _ _ => rfl) hc₁
    exact ⟨τ_acc ++ [.leak k], g₀, ms₀ ++ [m], hex₁, hnrc₁⟩
  · obtain ⟨τ'_pre, rfl, hcs_pre⟩ := coinSplit_append_of_all_nonRng
      (fun _ he => by rw [List.mem_singleton.mp he]; simp [eventKind]) hex'.1
    have hclean' := explainsCli_toClean hex' hnrc'
    obtain ⟨ms_pre, δ, rfl, hmp_pre, _⟩ := matchedPrefix_split_all_leak hwf.1 hclean'.matched
      (fun _ he => by simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; rfl)
    have hclean_pre := clean_prefix (matchedPrefix_length_eq hmp_pre) hclean'
    obtain ⟨hclean_inh_pre, hrel_pre, hopk_pre⟩ := hlive.cliLiveAt_of_cut ⟨g', ms_pre,
      ⟨hcs_pre, hmp_pre,
        _root_.Symbolic.Proofs.Swarm.SharedHelpers.outcomeFaithfulCli_prefix hex'.2.2.1 hclean_pre.1.2,
        _root_.Symbolic.Proofs.Swarm.SharedHelpers.rngLengthsFaithfulCli_prefix hex'.2.2.2⟩, hclean_pre.2⟩
    exact (cliLeak_step hwf hleaks1 hclean_inh_pre hrel_pre hopk_pre).2

/-- Base initialization, `clearSession`, and `.leak` stepping for `CliLiveAtCli`. -/
theorem init_clear_leak : InitClearLeakSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro interp' r S hwf hS who ok
    have hc_nil := init_clean_nil hwf hS who ok
    exact
      { noAdjRng := trivial
        witness := ⟨[], ⟨r.fresh, fun _ => []⟩, [],
          ⟨.nil, hc_nil.matched, ⟨hc_nil.1.2, fun _ _ hi => nomatch hi⟩, fun _ _ hi => nomatch hi⟩, hc_nil.2⟩
        cutRel := fun τ' ⟨_, _, hex', _⟩ => by
          cases hex'.1
          exact ⟨by rw [cliInit_leakRecords_eq_none]; exact pureCRel_nil hwf S who ok, cOpkRelC_nil⟩ }
  · intro _ _ _ _ _ _ _ _ p hlive
    exact { noAdjRng := hlive.noAdjRng, witness := hlive.witness, cutRel := fun τ' hinh =>
      let ⟨hrel, hopk⟩ := hlive.cutRel τ' hinh; ⟨pureCRel_clearSession p hrel, cOpkRelC_clearSession p hopk⟩ }
  · intro _ _ _ _ _ _ _ σ_acc leaks hwf hleaks hlive
    induction leaks generalizing σ_acc with
    | nil => rwa [List.append_nil]
    | cons e tl ih =>
      obtain ⟨k, hk, rfl⟩ := hleaks e (List.mem_cons_self ..)
      have hres := ih (fun e' he' => hleaks e' (List.mem_cons_of_mem _ he')) (cliLiveAtCli_leak_single hwf hk hlive)
      rwa [List.append_assoc] at hres

end L02

end Symbolic.Swarm.Coinsplit.Lift
