/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SlotsZ6FramePure -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyNoNewPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Trace Preservation of `SkippedKeySrcLt` and Frame Wrappers

Proves `SkippedKeySrcLt (runTraceMoves r₀ ms)` across all composed protocol moves
and derives premise-free `SkippedInstallByteFresh` step lemmas.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.RpkCli.Skr

cref_open
open Symbolic.Swarm.CREF.TR hiding runTrace_snoc
open Symbolic.Swarm.CREF.CliPure.TR
open DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.FreshSigma (run_bind_snd at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_append_non_entry logSkippedKeysTr logSkippedKeysTr_length
  getLocalState_snd)

private theorem noNewSkSnoc_of_act {r₀ : ProtocolSetup} {ms : List Move} {m : Move}
    (h : NoNewSk m.act) : NoNewSkSnoc r₀ ms m := fun s pk n seed rIdx src i hev => by
  rw [runTrace_snoc] at hev; exact h (runTraceMoves r₀ ms) s pk n seed rIdx src i hev

theorem noNewSkSnoc_aliceStart (r₀ : ProtocolSetup) (ms : List Move) (a b : Participant)
    (idStateIdx regIdxB : Nat) (h : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat) :
    NoNewSkSnoc r₀ ms (.aliceStart a b idStateIdx regIdxB h shown) :=
  noNewSkSnoc_of_act (by
    unfold Move.act
    exact NoNewSk.bind (NoNewSk.aliceStart a b idStateIdx regIdxB h) fun _ => NoNewSk.pure _)

/-! ## Preservation of `SkippedKeySrcLt` across moves -/

private def PreservesSkSrcFrom (n₀ : Nat) {α : Type} (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, n₀ ≤ tr.length → SkippedKeySrcLt tr → SkippedKeySrcLt (x.run tr).2.val

private theorem PreservesSkSrcFrom.of_noNewSk {n₀ : Nat} {α : Type} {x : Traceful α}
    (hx : NoNewSk x) : PreservesSkSrcFrom n₀ x := fun tr _ h s pk n seed rIdx src i hev =>
  Nat.lt_of_lt_of_le (h s pk n seed rIdx src i (hx tr s pk n seed rIdx src i hev))
    (Trace.length_le tr (x.run tr).2.val (x.run tr).2.property)

private theorem PreservesSkSrcFrom.bind {n₀ : Nat} {α β : Type} {x : Traceful α}
    {f : α → Traceful β} (hx : PreservesSkSrcFrom n₀ x)
    (hf : ∀ a, PreservesSkSrcFrom n₀ (f a)) : PreservesSkSrcFrom n₀ (x >>= f) := by
  intro tr hn₀ hsk
  have hle := Trace.length_le tr (x.run tr).2.val (x.run tr).2.property
  have h1 := hx tr hn₀ hsk
  rw [Traceful.run_bind]
  rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [h] at h1; exact h1
  · rw [h] at h1 hle; exact hf a trMid (Nat.le_trans hn₀ hle) h1

private theorem PreservesSkSrcFrom.prodCasesOn {n₀ : Nat} {α β γ : Type} (p : α × β)
    (f : α → β → Traceful γ) (hf : ∀ a b, PreservesSkSrcFrom n₀ (f a b)) :
    PreservesSkSrcFrom n₀ (Prod.casesOn p f) := by rcases p with ⟨a, b⟩; exact hf a b

private theorem PreservesSkSrcFrom.optionCasesOn {n₀ : Nat} {α β : Type}
    (o : Option α) (noneCase : Traceful β) (someCase : α → Traceful β)
    (hn : PreservesSkSrcFrom n₀ noneCase) (hs : ∀ a, PreservesSkSrcFrom n₀ (someCase a)) :
    PreservesSkSrcFrom n₀ (Option.casesOn o noneCase someCase) := by
  rcases o with _ | a; exacts [hn, hs a]

private theorem PreservesSkSrcFrom.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) :
    PreservesSkSrcFrom (src + 1) (TripleRatchet.logSkippedKeys s pk rIdx src ck n k) := by
  intro tr hsrc hsk
  rw [(RecvDec.logSkippedKeys_run s pk rIdx src ck n k tr).2]
  intro s' pk' n' seed' rIdx' src' i hev
  rw [logSkippedKeysTr_length]
  rcases eventLoggedAt_logSkippedKeysTr_iff s pk rIdx src ck n k tr _ i hev with h1 | ⟨_, _, heq⟩
  · have := hsk s' pk' n' seed' rIdx' src' i h1; omega
  · injection heq with _ _ _ _ _ hsrc_eq; omega

private theorem PreservesSkSrcFrom.bind_getLocalState {n₀ : Nat} {β : Type}
    (me : Participant) (stH : Nat) {f : TRState → Traceful β}
    (hf : ∀ st, PreservesSkSrcFrom (stH + 1) (f st)) :
    PreservesSkSrcFrom n₀ (PersistentLocalState.getLocalState me stH >>= f) := by
  intro tr _ hsk
  rw [run_bind_snd, getLocalState_snd]
  rcases hst : ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 with _ | st
  · exact hsk
  · have hlt : stH < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr stH
      rwa [at?_eq_some_of_getLocalState_some hst] at this
    exact hf st tr hlt hsk

private theorem PreservesSkSrcFrom.bobStartTail {n₀ : Nat} (b : Participant) (st : TRState)
    (msg : TRSignalMsg) (c : RecvChain) (skipped : Nat) (m seed pqSalt : DY.Bytes)
    (st' : TRState) :
    PreservesSkSrcFrom n₀ (do
      let childIdx := (← TripleRatchet.traceLength) + skipped + 2
      TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
        c.chainKey c.index skipped
      DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt
        msg.counter c.rIdx childIdx st') := by
  intro tr _ hsk
  let childIdx := tr.length + skipped + 2
  let tr₁ := logSkippedKeysTr (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
    c.chainKey c.index skipped tr
  let tr₂ := tr₁.append (⟨TREvent.Received b st.peer msg.ratchetKey msg.counter m⟩ : TREntry)
  let tr₃ := (tr₂.append (⟨TREvent.MessageKey (st.sessionInfo b) .receiver seed pqSalt
    msg.counter c.rIdx childIdx⟩ : TREntry)).append (⟨⟨b, st'⟩⟩ : StEntry)
  have hrun : ((do
      let childIdx := (← TripleRatchet.traceLength) + skipped + 2
      TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
        c.chainKey c.index skipped
      DY.ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
      TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt
        msg.counter c.rIdx childIdx st').run tr).2.val = tr₃ := by
    simp only [TripleRatchet.traceLength, TripleRatchet.logMessageKeyAndStore,
      DY.ProtocolEvent.logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1,
      Traceful.run_bind, Traceful.run_pure, Traceful.run_mk, RecvDec.logSkippedKeys_run]; rfl
  rw [hrun]; intro s pk n seed' rIdx src i hev
  have hlen₁ : tr₁.length = tr.length + skipped :=
    logSkippedKeysTr_length (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
      c.chainKey c.index skipped tr
  have hlen₃ : tr₃.length = tr.length + skipped + 3 := by
    dsimp only [tr₃, tr₂]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  rw [hlen₃]; simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  rw [at?_append_non_entry _ (⟨⟨b, st'⟩⟩ : StEntry) rfl i, ← DY.Trace.EventLoggedAt_eq_1] at hev
  have hev₁ := eventLoggedAt_append_trEntry_ne tr₁ _ _ (by rintro ⟨⟩) i
    (eventLoggedAt_append_trEntry_ne tr₂ _ _ (by rintro ⟨⟩) i hev)
  rcases eventLoggedAt_logSkippedKeysTr_iff (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
      c.chainKey c.index skipped tr _ i hev₁ with h0 | ⟨_, _, heq⟩
  · have := hsk s pk n seed' rIdx src i h0; omega
  · injection heq with _ _ _ _ _ hsrc_eq; omega

local macro "tr_sksrc" : tactic => `(tactic| repeat (first
  | with_reducible apply PreservesSkSrcFrom.bobStartTail
  | with_reducible apply PreservesSkSrcFrom.bind_getLocalState
  | with_reducible apply PreservesSkSrcFrom.logSkippedKeys
  | with_reducible apply PreservesSkSrcFrom.bind
  | with_reducible apply PreservesSkSrcFrom.prodCasesOn
  | with_reducible apply PreservesSkSrcFrom.optionCasesOn
  | (with_reducible apply PreservesSkSrcFrom.of_noNewSk;
     first | with_reducible apply NoNewSk.bobHandshake | tr_nosk)
  | split | with_reducible intro))

theorem skippedKeySrcLt_move_next (m : Move) {tr : ExecTrace} (h : SkippedKeySrcLt tr) :
    SkippedKeySrcLt (m.next tr) := by
  refine (?_ : PreservesSkSrcFrom 0 m.act) tr (Nat.zero_le _) h
  cases m with
  | setup a b withOpk => exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.setupAct a b withOpk)
  | aliceStart a b i r bh _ =>
    exact PreservesSkSrcFrom.of_noNewSk
      (NoNewSk.bind (NoNewSk.aliceStart a b i r bh) fun _ => NoNewSk.pure _)
  | bobStart b a kh r mh pq sp _ =>
    unfold Move.act
    refine PreservesSkSrcFrom.bind ?_ fun _ => PreservesSkSrcFrom.of_noNewSk (NoNewSk.pure _)
    sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]; tr_sksrc
  | decrypt =>
    unfold Move.act; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]; tr_sksrc
  | compromiseIK p i =>
    exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.bind (NoNewSk.compromiseIK p i) fun _ => NoNewSk.pure _)
  | compromiseSPK p i =>
    exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.bind (NoNewSk.compromiseSPK p i) fun _ => NoNewSk.pure _)
  | compromisePQSPK p i =>
    exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.bind (NoNewSk.compromisePQSPK p i) fun _ => NoNewSk.pure _)
  | compromiseOPK p i =>
    exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.bind (NoNewSk.compromiseOPK p i) fun _ => NoNewSk.pure _)
  | brkDH => exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.logEventPQ .BrokenDH)
  | brkKEM => exact PreservesSkSrcFrom.of_noNewSk (NoNewSk.logEventPQ .BrokenKEM)
  | _ =>
    exact PreservesSkSrcFrom.of_noNewSk (by
      unfold Move.act
      try unfold TripleRatchet.messageEncrypt
      try unfold TripleRatchet.messageEncryptAbort
      try unfold TripleRatchet.messageDecryptSkipped
      try unfold TripleRatchet.exposeKey
      try unfold TripleRatchet.exposeSpqr
      try unfold TripleRatchet.exposeSkipped
      tr_nosk)

theorem skippedKeySrcLt_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    SkippedKeySrcLt (runTraceMoves r₀ ms) := by
  have hgo : ∀ (l : List Move) (tr : ExecTrace), SkippedKeySrcLt tr →
      SkippedKeySrcLt (runMoves l tr).1 := fun l => by
    induction l with
    | nil => exact fun _ h => h
    | cons m rest ih => exact fun tr h => ih (m.next tr) (skippedKeySrcLt_move_next m h)
  exact hgo ms (setupTrace r₀)
    (skippedKeySrcLt_move_next (.setup r₀.alice r₀.bob r₀.withOpk) fun _ _ _ _ _ _ i h => by
      have hlen := Trace.at?_eq_some_implies_length_le (EntryT := TREntry) (Trace.nil : ExecTrace) i
      rw [DY.Trace.EventLoggedAt_eq_1] at h; rw [h, DY.Trace.length_eq_1] at hlen; omega)

/-! ## Step lemmas for `SkippedInstallByteFresh` -/

theorem skippedInstallByteFresh_snoc_of_noNewSk'
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) (m : Move) (hno_new : NoNewSkSnoc r₀ ms m)
    (h1 : SkippedInstallByteFresh interpretation S g r₀ ms) :
    SkippedInstallByteFresh interpretation S g r₀ (ms ++ [m]) :=
  skippedInstallByteFresh_of_le_of_noNewSk interpretation S g r₀ ms (ms ++ [m]) h1
    (skippedKeySrcLt_runTrace r₀ ms)
    (by rw [runTrace_snoc]; exact (m.act.run (runTraceMoves r₀ ms)).2.property) hno_new

theorem skippedInstallByteFresh_encrypt'
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) (me : Participant) (stH coinsLen pqIdx : Nat)
    (wrap : Option (Nat × Nat) := none) (h1 : SkippedInstallByteFresh interpretation S g r₀ ms) :
    SkippedInstallByteFresh interpretation S g r₀ (ms ++ [.encrypt me stH coinsLen pqIdx wrap]) :=
  skippedInstallByteFresh_snoc_of_noNewSk' interpretation S g r₀ ms _
    (noNewSkSnoc_of_act (by unfold Move.act TripleRatchet.messageEncrypt; tr_nosk)) h1

theorem skippedInstallByteFresh_decryptSkipped'
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) (me : Participant) (stH msgH evH pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool := false)
    (h1 : SkippedInstallByteFresh interpretation S g r₀ ms) :
    SkippedInstallByteFresh interpretation S g r₀
      (ms ++ [.decryptSkipped me stH msgH evH pqIdx spqrMsgIdx wrapped]) :=
  skippedInstallByteFresh_snoc_of_noNewSk' interpretation S g r₀ ms _
    (noNewSkSnoc_of_act (by unfold Move.act TripleRatchet.messageDecryptSkipped; tr_nosk)) h1

end Symbolic.Swarm.CREF.CliPure.RpkCli.Skr
