/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- shake: keep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvSend -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Bob's Session Base-Key Invariant Across Ratchet and Non-Start Moves

Proves `NewBobSinfo` and `BobRecordBaseKeyInSession` preservation (`bks_oneMove`,
`bks_xplBlock_recv`, `bks_xplBlock_send`) across Triple Ratchet steps and all moves that do not
start a Bob session, using `TR.MessageKeyCurrentInv` and `DyWP.CompStepWP`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.TripleRatchet (isCurrentSnapshot_eq_at?)

cref_open

open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain TRState TREvent kdfCk
  setRecvChain logSkippedKeys logMessageKeyAndStore isCurrentSnapshot messageEncrypt
  messageDecrypt messageDecryptSkipped)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompTrace.CompRun (run_logEvent_bind_snd
  run_logMessageKeyAndStore_snd)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (run_logSkippedKeys_bind_snd)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_messageEncrypt step_messageDecryptSkipped)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps preserves_aliceStart_honest
  logSkippedKeys_run_fst_and_len)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP (NoNewTRStore noNewTRStore_logSkippedKeys
  preserves_bobStart_tail_at preserves_messageDecrypt_tail_at logSkippedKeys_preserves)

/-! ## `IsCurrentSnapshotBefore` and `MessageKeyCurrentInv` -/

/-- Snapshot `parent` is stored on `tr` before `j` and no index `k` with `parent < k < j` stores a
`TRState` with the same `(participant, initiator)`. -/
@[expose] def IsCurrentSnapshotBefore (tr : ExecTrace) (parent j : Nat) : Prop :=
  ∃ e : TRStEntry, (tr.at? parent : Option TRStEntry) = some e ∧ parent < j ∧
    ∀ k (e' : TRStEntry), parent < k → k < j → (tr.at? k : Option TRStEntry) = some e' →
      (e'.st.participant != e.st.participant ||
        e'.st.state.initiator != e.st.state.initiator) = true

/-- Every `TREvent.MessageKey` logged at index `j` with `parent ≠ j + 1`
reads a snapshot `parent` that was current up to `j`. -/
@[expose] def MessageKeyCurrentInv (tr : ExecTrace) : Prop :=
  ∀ s dir seed salt n rIdx parent j,
    tr.EventLoggedAt (TREvent.MessageKey s dir seed salt n rIdx parent) j →
    parent ≠ j + 1 →
    IsCurrentSnapshotBefore tr parent j

private theorem at?_eq_of_le_of_lt {E : Type} [ExecTraceTypes.Has E]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le tr tr' i hi hle]

theorem IsCurrentSnapshotBefore.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {parent j : Nat} (hj : j ≤ tr.length) (h : IsCurrentSnapshotBefore tr parent j) :
    IsCurrentSnapshotBefore tr' parent j := by
  obtain ⟨e, he, hplt, hno⟩ := h
  refine ⟨e, at?_le_some hle he, hplt, fun k e' hpk hkj hk' => ?_⟩
  rw [at?_eq_of_le_of_lt hle (by omega)] at hk'
  exact hno k e' hpk hkj hk'

theorem isCurrentSnapshotBefore_of_isCurrentSnapshot {tr : ExecTrace} {parent : Nat}
    (hc : isCurrentSnapshot tr parent = true) :
    IsCurrentSnapshotBefore tr parent tr.length := by
  sym_zeta_simp [isCurrentSnapshot_eq_at?] at hc
  rcases he : (tr.at? parent : Option TRStEntry) with _ | e <;> rw [he] at hc
  · cases hc
  · have hplt : parent < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr parent
      rwa [he] at this
    refine ⟨e, he, hplt, fun k e' hpk hkj hk => ?_⟩
    have hall := List.all_eq_true.mp hc k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    rwa [hk] at hall

theorem isCurrentSnapshot_of_isCurrentSnapshotBefore {tr₀ tr : ExecTrace}
    (hle : tr₀ ≤ tr) {parent j : Nat} (hj : tr₀.length ≤ j) (hplt : parent < tr₀.length)
    (h : IsCurrentSnapshotBefore tr parent j) :
    isCurrentSnapshot tr₀ parent = true := by
  obtain ⟨e, he, _, hno⟩ := h
  have he₀ : (tr₀.at? parent : Option TRStEntry) = some e := by
    rwa [← at?_eq_of_le_of_lt hle hplt]
  sym_zeta_simp [isCurrentSnapshot_eq_at?]
  rw [he₀]; dsimp only; rw [List.all_eq_true]
  intro k hk
  obtain ⟨hk1, hk2⟩ := List.mem_range'_1.mp hk
  rcases hk_at : (tr₀.at? k : Option TRStEntry) with _ | e'
  · rfl
  · exact hno k e' (by omega) (by omega) (at?_le_some hle hk_at)

private theorem isCurrentSnapshot_of_noNewTRStore {tr tr' : ExecTrace} {parent : Nat}
    (hle : tr ≤ tr') (hnns : NoNewTRStore tr tr')
    (hc : isCurrentSnapshot tr parent = true) : isCurrentSnapshot tr' parent = true := by
  obtain ⟨e, he, _, hno⟩ := isCurrentSnapshotBefore_of_isCurrentSnapshot hc
  sym_zeta_simp [isCurrentSnapshot_eq_at?]
  rw [at?_le_some hle he]; dsimp only; rw [List.all_eq_true]
  intro k hk
  obtain ⟨hk1, _⟩ := List.mem_range'_1.mp hk
  rcases hk_at : (tr'.at? k : Option TRStEntry) with _ | ⟨⟨p', st'⟩⟩
  · rfl
  · have hk0 : (tr.at? k : Option TRStEntry) = some ⟨⟨p', st'⟩⟩ := hnns p' st' k hk_at
    have hlt : k < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr k
      rwa [hk0] at this
    exact hno k ⟨⟨p', st'⟩⟩ (by omega) hlt hk0

/-! ## Step Preservation and Reachability for `MessageKeyCurrentInv` -/

private theorem messageKeyCurrentInv_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {x : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option TREntry) = none)
    (h : MessageKeyCurrentInv tr) : MessageKeyCurrentInv (tr.append x) := by
  intro s dir seed salt n rIdx parent j hlog hne
  have hlog0 := eventLoggedAt_append_other hnone hlog
  have hj : j ≤ tr.length := Nat.le_of_lt (Trace.EventLoggedAt_implies_i_le_length _ j tr hlog0)
  exact (h s dir seed salt n rIdx parent j hlog0 hne).mono (Trace.append_le tr x) hj

private theorem messageKeyCurrentInv_append_tr_nonMK {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s dir seed salt n rIdx parent, ev ≠ TREvent.MessageKey s dir seed salt n rIdx parent)
    (h : MessageKeyCurrentInv tr) : MessageKeyCurrentInv (tr.append (TREvE ev)) := by
  intro s dir seed salt n rIdx parent j hlog hne
  rcases eventLoggedAt_append_same hlog with ⟨hj, hlog0⟩ | ⟨_, heq⟩
  · exact (h s dir seed salt n rIdx parent j hlog0 hne).mono (Trace.append_le tr _) (Nat.le_of_lt hj)
  · exact absurd heq (hev s dir seed salt n rIdx parent)

private theorem messageKeyCurrentInv_append_mk_eq {tr : ExecTrace}
    {s : SessionInfo} {dir : KeyDir} {seed salt : Bytes} {n : UInt32} {rIdx : Nat}
    (h : MessageKeyCurrentInv tr) :
    MessageKeyCurrentInv
      (tr.append (TREvE (TREvent.MessageKey s dir seed salt n rIdx (tr.length + 1)))) := by
  intro s' dir' seed' salt' n' rIdx' parent' j hlog hne
  rcases eventLoggedAt_append_same hlog with ⟨hj, hlog0⟩ | ⟨rfl, heq⟩
  · exact (h s' dir' seed' salt' n' rIdx' parent' j hlog0 hne).mono
      (Trace.append_le tr _) (Nat.le_of_lt hj)
  · cases heq; exact absurd rfl hne

private theorem messageKeyCurrentInv_append_mk_current {tr : ExecTrace}
    {s : SessionInfo} {dir : KeyDir} {seed salt : Bytes} {n : UInt32} {rIdx parent : Nat}
    (hc : isCurrentSnapshot tr parent = true) (h : MessageKeyCurrentInv tr) :
    MessageKeyCurrentInv
      (tr.append (TREvE (TREvent.MessageKey s dir seed salt n rIdx parent))) := by
  intro s' dir' seed' salt' n' rIdx' parent' j hlog hne
  rcases eventLoggedAt_append_same hlog with ⟨hj, hlog0⟩ | ⟨rfl, heq⟩
  · exact (h s' dir' seed' salt' n' rIdx' parent' j hlog0 hne).mono
      (Trace.append_le tr _) (Nat.le_of_lt hj)
  · cases heq
    exact (isCurrentSnapshotBefore_of_isCurrentSnapshot hc).mono
      (Trace.append_le tr _) (Nat.le_refl tr.length)

private theorem mkInv_logSkippedKeys (s : SessionInfo) (pk : Bytes) (rIdx src k : Nat)
    (ck : Bytes) (n : UInt32) (tr : ExecTrace) (h : MessageKeyCurrentInv tr) :
    MessageKeyCurrentInv ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val :=
  logSkippedKeys_preserves (P := fun _ _ => True) (fun _ _ => trivial) (fun _ => trivial)
    (fun _ => messageKeyCurrentInv_append_tr_nonMK (by rintro _ _ _ _ _ _ _ ⟨⟩))
    s pk rIdx src k ck n tr trivial h

private theorem mkInv_step_current {t tr' : ExecTrace} {me : Participant} {stNew : TRState}
    {s : SessionInfo} {dir : KeyDir} {seed pqSalt : Bytes} {n : UInt32} {rIdx src : Nat}
    (hle : t ≤ tr') (hnn : NoNewTRStore t tr')
    (hPre : isCurrentSnapshot t src = true) (hInv : MessageKeyCurrentInv tr') :
    MessageKeyCurrentInv
      ((tr'.append (TREvE (.MessageKey s dir seed pqSalt n rIdx src))).append (TRStE me stNew)) :=
  messageKeyCurrentInv_append_other rfl
    (messageKeyCurrentInv_append_mk_current (isCurrentSnapshot_of_noNewTRStore hle hnn hPre) hInv)

/-- Every reachable trace satisfies `MessageKeyCurrentInv`. -/
theorem messageKeyCurrentInv_reachable {tr : ExecTrace}
    (hReach : tr.Reachable reachability) : MessageKeyCurrentInv tr := by
  have hO : ∀ {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} {e : E},
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none →
      MessageKeyCurrentInv t → MessageKeyCurrentInv (t.append e) :=
    fun hnone h => messageKeyCurrentInv_append_other hnone h
  have hT : ∀ {t : ExecTrace} {ev : TREvent},
      (∀ s dir seed salt n rIdx p, ev ≠ .MessageKey s dir seed salt n rIdx p) →
      MessageKeyCurrentInv t → MessageKeyCurrentInv (t.append (TREvE ev)) :=
    fun hev h => messageKeyCurrentInv_append_tr_nonMK hev h
  refine reachability_of_steps MessageKeyCurrentInv
    (fun _ _ _ _ _ _ _ _ h _ => by
      simp only [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.nil_length_not_lt,
        ↓reduceDIte, reduceCtorEq] at h)
    (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
    (fun _ _ hmk _ => hT hmk) ?_ ?_ ?_ ?_ ?_ hReach
  · intro a b idH regB bh t _
    exact preserves_aliceStart_honest (fun _ _ => hO rfl) (fun _ _ => hO rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ => hO rfl)
      (fun _ _ _ _ _ => hT (by rintro _ _ _ _ _ _ _ ⟨⟩))
      (fun _ _ => hO rfl) (fun _ _ _ => hO rfl) a b idH regB bh t
  · intro b a kh regA mh pqIdx spqrIdx t _ hInv
    refine preserves_bobStart_tail_at b a kh regA mh pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ => hO rfl) (fun _ _ => hO rfl)
      fun sB sS sQ o ikA ek ct keys raw msg seed c' spqr' key pqSalt m tr_pre
        _ _ _ _ _ _ _ _ _ _ _ _ hInv_pre => ?_
    dsimp only
    let dhs := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32
    let st := Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedSt a (dhPk sB) ikA keys sS
      msg.ratchetKey dhs
    let c := Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedChain keys msg.ratchetKey sS
    let tr1 := tr_pre.append (PQEvE (.BobDone b a (dhPk sB) ikA (dhPk sS)
      (PQKem.kemPk sQ) (o.map dhPk) ek ct keys))
    let tr2 := tr1.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs)))
    let tr3 := tr2.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
    let tr4 := tr3.append (CEvE (.HandshakeSession (st.sessionInfo b) tr_pre.length))
    let skipped := msg.counter.toNat - c.index.toNat
    let childIdx := tr4.length + skipped + 2
    let tr5 := ((logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
      c.chainKey c.index skipped).run tr4).2.val
    rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
      run_logMessageKeyAndStore_snd]
    have hInv4 : MessageKeyCurrentInv tr4 := hO rfl (hT (by rintro _ _ _ _ _ _ _ ⟨⟩)
      (hT (by rintro _ _ _ _ _ _ _ ⟨⟩) (hO rfl hInv_pre)))
    have hInv5 : MessageKeyCurrentInv tr5 := mkInv_logSkippedKeys _ _ _ _ _ _ _ _ hInv4
    have hlen5 : tr5.length = tr4.length + skipped :=
      (logSkippedKeys_run_fst_and_len _ _ _ _ _ _ _ _).2
    let tr6 := tr5.append (TREvE (.Received b st.peer msg.ratchetKey msg.counter m))
    have hlen6 : tr6.length + 1 = tr4.length + skipped + 2 := by
      simp only [tr6, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen5]
    have hInv6 : MessageKeyCurrentInv tr6 := hT (by rintro _ _ _ _ _ _ _ ⟨⟩) hInv5
    change MessageKeyCurrentInv
      ((tr6.append (TREvE (.MessageKey (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx
        (tr4.length + skipped + 2)))).append (TRStE b _))
    rw [← hlen6]
    exact hO rfl (messageKeyCurrentInv_append_mk_eq hInv6)
  · intro me stH coinsLen pqIdx t _ hPre hInv
    exact step_messageEncrypt me stH coinsLen pqIdx hInv (fun _ _ _ => hO rfl (hO rfl (hO rfl hInv)))
      fun _ _ _ _ _ _ => hO rfl (mkInv_step_current
        (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.le_trans _ _ _ (Trace.append_le _ _)
          (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _))))
        (NoNewTRStore.trans (NoNewTRStore.append_other rfl) (NoNewTRStore.trans
          (NoNewTRStore.append_other rfl) (NoNewTRStore.trans (NoNewTRStore.append_other rfl)
            (NoNewTRStore.append_other rfl))))
        hPre (hT (by rintro _ _ _ _ _ _ _ ⟨⟩) (hO rfl (hO rfl (hO rfl hInv)))))
  · intro me stH msgH pqIdx spqrIdx t _ hPre hInv
    refine preserves_messageDecrypt_tail_at me stH msgH pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ _ => hO rfl) (fun _ _ _ hmk _ => hT hmk)
      fun _ st c c' _ msg seed spqr' _ pqSalt m _ tr_t _ _ _ _ _ _ _ hle _ hnns hInv_t => ?_
    let skAct := logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stH
      c.chainKey c.index (msg.counter.toNat - c.index.toNat)
    let tr5 := (skAct.run tr_t).2.val
    let tr6 := tr5.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))
    rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
      run_logMessageKeyAndStore_snd]
    have hle6 : t ≤ tr6 := Trace.le_trans _ _ _ hle
      (Trace.le_trans _ _ _ (skAct.run tr_t).2.property (Trace.append_le tr5 _))
    have hn6 : NoNewTRStore t tr6 := NoNewTRStore.trans hnns
      (NoNewTRStore.trans (noNewTRStore_logSkippedKeys _ _ _ _ _ _ _ tr_t)
        (NoNewTRStore.append_other rfl))
    exact mkInv_step_current (tr' := tr6) hle6 hn6 hPre
      (hT (by rintro _ _ _ _ _ _ _ ⟨⟩) (mkInv_logSkippedKeys _ _ _ _ _ _ _ _ hInv_t))
  · intro me stH msgH evH pqIdx spqrIdx t _ hPre hInv
    exact step_messageDecryptSkipped me stH msgH evH pqIdx spqrIdx hInv (fun _ _ _ _ _ => hO rfl hInv)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        mkInv_step_current
          (Trace.le_trans _ _ _ (Trace.append_le _ _)
            (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)))
          (NoNewTRStore.trans (NoNewTRStore.append_other rfl)
            (NoNewTRStore.trans (NoNewTRStore.append_other rfl) (NoNewTRStore.append_other rfl)))
          hPre (hT (by rintro _ _ _ _ _ _ _ ⟨⟩) (hT (by rintro _ _ _ _ _ _ _ ⟨⟩) (hO rfl hInv)))

/-! ## Extraction Corollaries for `decrypt` and `decryptSkipped` Moves -/

private def NoNewReceived (tr t : ExecTrace) : Prop :=
  ∀ i, tr.length ≤ i → ∀ p q pk n m, ¬ t.EventLoggedAt (TREvent.Received p q pk n m) i

private def HasLoggedMessageKeyFrom (tr t : ExecTrace) (stateIdx : Nat) : Prop :=
  stateIdx < tr.length ∧ ∃ s dir seed pqSalt n rIdx j, tr.length ≤ j ∧
    t.EventLoggedAt (TREvent.MessageKey s dir seed pqSalt n rIdx stateIdx) j

private def Dich (tr₀ : ExecTrace) (stateIdx : Nat) (t : ExecTrace) : Prop :=
  NoNewReceived tr₀ t ∨ HasLoggedMessageKeyFrom tr₀ t stateIdx

private theorem HasLoggedMessageKeyFrom.mono {tr₀ t₁ t₂ : ExecTrace} {stH : Nat}
    (hle : t₁ ≤ t₂) (h : HasLoggedMessageKeyFrom tr₀ t₁ stH) :
    HasLoggedMessageKeyFrom tr₀ t₂ stH := by
  obtain ⟨hst, s, dir, seed, pqSalt, n, rIdx, j, hj, hlog⟩ := h
  exact ⟨hst, s, dir, seed, pqSalt, n, rIdx, j, hj, eventLoggedAt_mono hle hlog⟩

private theorem noNewReceived_refl (tr : ExecTrace) : NoNewReceived tr tr :=
  fun i hi _ _ _ _ _ hlog => Nat.not_lt.mpr hi (Trace.EventLoggedAt_implies_i_le_length _ i tr hlog)

private theorem dich_append_other {E : Type} [ExecTraceTypes.Has E] {tr₀ t : ExecTrace}
    {stH : Nat} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : Dich tr₀ stH t) : Dich tr₀ stH (t.append e) :=
  h.imp (fun hno i hi p q pk n m hl => hno i hi p q pk n m (eventLoggedAt_append_other hnone hl))
    (HasLoggedMessageKeyFrom.mono (Trace.append_le t e))

private theorem dich_append_tr_nonRcv {tr₀ t : ExecTrace} {stH : Nat} {ev : TREvent}
    (hev : ∀ p q pk n m, ev ≠ TREvent.Received p q pk n m) (h : Dich tr₀ stH t) :
    Dich tr₀ stH (t.append (TREvE ev)) :=
  h.imp (fun hno i hi p q pk n m hl =>
      (eventLoggedAt_append_same hl).elim (fun ⟨_, h0⟩ => hno i hi p q pk n m h0)
        fun ⟨_, heq⟩ => hev p q pk n m heq)
    (HasLoggedMessageKeyFrom.mono (Trace.append_le t _))

private theorem hasLoggedMessageKeyFrom_append_mk_st {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr)
    {stH : Nat} (hst : stH < tr₀.length) (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx : Nat) (st : TRState) :
    HasLoggedMessageKeyFrom tr₀
      ((tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx stH))).append (TRStE me st)) stH :=
  ⟨hst, s, dir, seed, pqSalt, n, rIdx, tr.length, Trace.length_le _ _ hle,
    eventLoggedAt_mono (Trace.append_le _ _) (eventLoggedAt_here tr _)⟩

private theorem messageDecrypt_dichotomy (me : Participant) (stH msgH pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    Dich tr stH ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val := by
  refine preserves_messageDecrypt_tail_at (Inv := Dich tr stH) me stH msgH pqIdx spqrMsgIdx
    (.inl (noNewReceived_refl tr)) (dich_append_other rfl) (fun _ _ _ _ _ _ => dich_append_other rfl)
    (fun _ _ _ _ hrcv => dich_append_tr_nonRcv hrcv)
    fun st0 st c c' _ msg seed spqr' _ pqSalt m _ tr_t hst0 _ _ _ _ _ _ hle _ _ _ => ?_
  have hst_lt : stH < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr stH
    rwa [hst0] at this
  let skAct := logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stH
    c.chainKey c.index (msg.counter.toNat - c.index.toNat)
  let tr5 := (skAct.run tr_t).2.val
  let tr6 := tr5.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))
  rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
    run_logMessageKeyAndStore_snd]
  have hle_rcv : tr ≤ tr6 := Trace.le_trans _ _ _ hle
    (Trace.le_trans _ _ _ (skAct.run tr_t).2.property (Trace.append_le tr5 _))
  exact .inr (hasLoggedMessageKeyFrom_append_mk_st (tr := tr6) hle_rcv hst_lt me _ .receiver
    seed pqSalt msg.counter c.rIdx _)

private theorem messageDecryptSkipped_dichotomy (me : Participant)
    (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    Dich tr stH ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val :=
  step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx (.inl (noNewReceived_refl tr))
    (fun _ _ _ _ _ => dich_append_other rfl (.inl (noNewReceived_refl tr)))
    fun _ _ _ s _ n seed rIdx _ _ _ pqSalt _ hst _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hst_lt : stH < tr.length := by
        have := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr stH
        rwa [hst] at this
      .inr (hasLoggedMessageKeyFrom_append_mk_st
        (Trace.le_trans _ _ _ (Trace.append_le _ _)
          (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)))
        hst_lt me s .receiver seed pqSalt n rIdx _)

private theorem not_accept_of_noNewReceived {tr t : ExecTrace} (stateIdx msgIdx : Nat)
    (wrapped : Bool) (h : NoNewReceived tr t) :
    ¬ ∃ v ∈ decVis tr t stateIdx msgIdx wrapped ++ exposures tr t, v.kind = .accept := by
  have hrp : receivedPlaintext tr t = none := by
    unfold receivedPlaintext; rw [List.findSome?_eq_none_iff]
    intro i hi
    obtain ⟨hlo, _⟩ := List.mem_range'_1.mp hi
    simp only [DY.Trace.getEventAt_eq_1]
    rcases hat : (t.at? i : Option TREntry) with _ | ⟨⟨ev⟩⟩
    · rfl
    · cases ev with
      | Received p q pk n m =>
        exact False.elim (h i hlo p q pk n m ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr hat))
      | _ => rfl
  rintro ⟨v, hv, hk⟩
  rcases List.mem_append.mp hv with hv | hv
  · unfold decVis at hv; rw [hrp] at hv
    simp only [Option.map_none, Option.toList_none, List.append_nil, List.mem_append,
      List.mem_map] at hv
    rcases hv with hv | ⟨_, _, rfl⟩
    · rcases hm : tr.getMessageSentAt msgIdx with _ | b <;> simp [hm] at hv
      subst hv; cases hk
    · cases hk
  · have := xpl_exposures_kind hv; rw [hk] at this; cases this

private theorem isCurrentSnapshot_of_dich {tr t : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} (hle : tr ≤ t) (hreach : t.Reachable reachability)
    (hdich : Dich tr stateIdx t)
    (hacc : ∃ v ∈ decVis tr t stateIdx msgIdx wrapped ++ exposures tr t, v.kind = .accept) :
    isCurrentSnapshot tr stateIdx = true := by
  rcases hdich with hno | ⟨hst, s, dir, seed, pqSalt, n, rIdx, j, hj, hlog⟩
  · exact False.elim (not_accept_of_noNewReceived stateIdx msgIdx wrapped hno hacc)
  · exact isCurrentSnapshot_of_isCurrentSnapshotBefore hle hj hst
      (messageKeyCurrentInv_reachable hreach s dir seed pqSalt n rIdx stateIdx j hlog (by omega))

/-- If a `Move.decrypt` from `tr` reaches a reachable trace and emits an `.accept` visible entry,
the snapshot `stateIdx` it reads is current on `tr`. -/
theorem isCurrentSnapshot_of_decrypt_accept {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hreach : ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next
      tr).Reachable reachability)
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .accept) :
    isCurrentSnapshot tr stateIdx = true := by
  have hnext : (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr).2.val :=
    XplSteps.xrun_bind_unit _ tr
  exact isCurrentSnapshot_of_dich (Move.le_next _ tr) hreach
    (hnext ▸ messageDecrypt_dichotomy me stateIdx msgIdx pqIdx spqrMsgIdx tr) hacc

/-- If a `Move.decryptSkipped` from `tr` reaches a reachable trace and emits an `.accept` visible
entry, the snapshot `stateIdx` it reads is current on `tr`. -/
theorem isCurrentSnapshot_of_decryptSkipped_accept {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx evIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hreach : ((Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped).next
      tr).Reachable reachability)
    (hacc : ∃ v ∈ (Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .accept) :
    isCurrentSnapshot tr stateIdx = true := by
  have hnext : (Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped).next tr =
      ((messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx).run tr).2.val :=
    XplSteps.xrun_bind_unit _ tr
  exact isCurrentSnapshot_of_dich (Move.le_next _ tr) hreach
    (hnext ▸ messageDecryptSkipped_dichotomy me stateIdx msgIdx evIdx pqIdx spqrMsgIdx tr) hacc

private theorem runMoves_vis_eq_nil_of_invisible : ∀ (tr : ExecTrace) (δ : List Move),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = []
  | _, [], _ => rfl
  | tr, m :: δ, ⟨⟨hv, _⟩, hδ⟩ => by
    rw [runMoves_cons_snd, hv, List.nil_append]
    exact runMoves_vis_eq_nil_of_invisible (m.next tr) δ hδ

/-- In an accepting block `blk` explained by `pre ++ m :: post` with invisible `pre` and `post`, if
`m` is `decrypt` or `decryptSkipped`, then `m` reads a current snapshot on
`runTraceMoves r (ms₀ ++ pre)`. -/
theorem rcvCurrentSnapshot_of_xplBlock {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₀ pre post : List Move}
    {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    match m with
    | .decrypt _ stateIdx .. => isCurrentSnapshot (runTraceMoves r (ms₀ ++ pre)) stateIdx = true
    | .decryptSkipped _ stateIdx .. =>
      isCurrentSnapshot (runTraceMoves r (ms₀ ++ pre)) stateIdx = true
    | _ => True := by
  have htr_pre : (runMoves pre (runTraceMoves r ms₀)).1 = runTraceMoves r (ms₀ ++ pre) :=
    (runTrace_append r ms₀ pre).symm
  have hvis_eq : (runMoves (pre ++ m :: post) (runTraceMoves r ms₀)).2 =
      m.vis (runTraceMoves r (ms₀ ++ pre)) := by
    rw [congrArg Prod.snd (runMoves_append pre (m :: post) (runTraceMoves r ms₀)),
      runMoves_vis_eq_nil_of_invisible _ _ hpre, List.nil_append,
      runMoves_cons_snd, runMoves_vis_eq_nil_of_invisible _ _ hpost, List.append_nil, htr_pre]
  obtain ⟨e, he, hek⟩ := hacc
  obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hB.matched e he
  rw [hvis_eq] at hv
  have hvk : v.kind = .accept := by rw [xpl_kind_of_matches hev, hek]
  have hreach_m : (m.next (runTraceMoves r (ms₀ ++ pre))).Reachable reachability := by
    have hall := hB.run.2.2.1.2.2 (ms₀ ++ pre ++ [m]).length
    have hsplit : ms₀ ++ (pre ++ m :: post) = (ms₀ ++ pre ++ [m]) ++ post := by simp
    rw [hsplit, List.take_left, runTrace_snoc] at hall
    exact hall
  cases m with
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    exact isCurrentSnapshot_of_decrypt_accept hreach_m ⟨v, hv, hvk⟩
  | decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped =>
    exact isCurrentSnapshot_of_decryptSkipped_accept hreach_m ⟨v, hv, hvk⟩
  | _ => trivial

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF

open COMPOSED.CompTrace (eventLoggedAt_mono)
open DY.ProtocolEvent (logEvent_eq_1)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE TREvE CEvE PQEvE TRStEntry Preserves
  bind_aliceHandshake_at)
open Symbolic.Proofs.DyWP.CompStepWP (TraceWP preserves_genRand preserves_sendMessage
  preserves_logEvent_pq preserves_logEvent_tr preserves_logEvent_c preserves_storeLocalState_tr
  preserves_messageEncryptAbort)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo KeyDir)

private theorem bksTR_at?_none_of_ge {EntryT : Type} [DY.TraceEntryHas EntryT ExecTrace.Entry]
    {tr : ExecTrace} {j : Nat} (hj : tr.length ≤ j) : (tr.at? j : Option EntryT) = none := by
  simp only [DY.Trace.at?, show ¬ j < tr.length by omega, dite_false]

/-! ## Parent-Snapshot Linkage via `MessageKey` Events -/

/-- Every Bob snapshot stored at index `≥ tr₀.length` in `t` shares `sessionInfo` with some Bob
snapshot `k₀` in `tr₀` referenced as parent by a `MessageKey` event logged at index `≥ tr₀.length`. -/
@[expose] def BkNew (bob : Participant) (tr₀ t : ExecTrace) : Prop :=
  ∀ (j : Nat) (st : TRState), tr₀.length ≤ j → (t.at? j : Option TRStEntry) = some ⟨⟨bob, st⟩⟩ →
    ∃ (k₀ : Nat) (st₀ : TRState), (tr₀.at? k₀ : Option TRStEntry) = some ⟨⟨bob, st₀⟩⟩ ∧
      st₀.sessionInfo bob = st.sessionInfo bob ∧
      ∃ (i : Nat) (s : SessionInfo) (dir : KeyDir) (seed salt : DY.Bytes) (n : UInt32) (rIdx : Nat),
        tr₀.length ≤ i ∧ t.EventLoggedAt (TREvent.MessageKey s dir seed salt n rIdx k₀) i

theorem bkNew_refl (bob : Participant) (tr₀ : ExecTrace) : BkNew bob tr₀ tr₀ := fun _ _ hj hat => by
  rw [bksTR_at?_none_of_ge hj] at hat; cases hat

theorem newBobSinfo_of_bkNew {bob : Participant} {tr₀ t : ExecTrace} (hle : tr₀ ≤ t)
    (hinv : TR.MessageKeyCurrentInv t) (h : BkNew bob tr₀ t) : NewBobSinfo bob tr₀ t := by
  intro j st hj hat
  obtain ⟨k₀, st₀, hat₀, hs, i, s, dir, seed, salt, n, rIdx, hi, hlog⟩ := h j st hj hat
  have hk₀ : k₀ < tr₀.length := bks_lt_length_of_at? hat₀
  exact ⟨k₀, st₀, hat₀, TR.isCurrentSnapshot_of_isCurrentSnapshotBefore hle hi hk₀
    (hinv s dir seed salt n rIdx k₀ i hlog (by omega)), hs⟩

theorem BkNew.ext {bob : Participant} {tr₀ t t' : ExecTrace} (h : BkNew bob tr₀ t) (hle : t ≤ t')
    (hst : ∀ j, t.length ≤ j → (t'.at? j : Option TRStEntry) = none) : BkNew bob tr₀ t' := by
  intro j st hj hat
  by_cases hjt : j < t.length
  · rw [XplSteps.xat?_le_eq hle hjt] at hat
    obtain ⟨k₀, st₀, hat₀, hs, i, s, dir, seed, salt, n, rIdx, hi, hlog⟩ := h j st hj hat
    exact ⟨k₀, st₀, hat₀, hs, i, s, dir, seed, salt, n, rIdx, hi, eventLoggedAt_mono hle hlog⟩
  · rw [hst j (Nat.le_of_not_lt hjt)] at hat; cases hat

theorem bkNew_append_non_st {bob : Participant} {tr₀ t : ExecTrace} {E : Type} [ExecTraceTypes.Has E] (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : BkNew bob tr₀ t) : BkNew bob tr₀ (t.append e) := by
  refine h.ext (DY.Trace.append_le t e) fun j hj => ?_
  by_cases hj' : j < (t.append e).length
  · obtain rfl : j = t.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj'; omega
    rw [show ((t.append e).at? t.length : Option TRStEntry) =
        DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) from by
      simp [DY.Trace.at?, DY.Trace.append_eq_1, DY.Trace.at_eq_2, DY.Trace.length_eq_2], hnone]
  · exact bksTR_at?_none_of_ge (Nat.le_of_not_lt hj')

theorem bkNew_append_st_ne {bob me : Participant} {tr₀ t : ExecTrace} {st : TRState}
    (hne : me ≠ bob) (h : BkNew bob tr₀ t) : BkNew bob tr₀ (t.append (TRStE me st)) := by
  intro j st' hj hat
  by_cases hjt : j < t.length
  · rw [XplSteps.xat?_le_eq (DY.Trace.append_le t _) hjt] at hat
    obtain ⟨k₀, st₀, hat₀, hs, i, s, dir, seed, salt, n, rIdx, hi, hlog⟩ := h j st' hj hat
    exact ⟨k₀, st₀, hat₀, hs, i, s, dir, seed, salt, n, rIdx, hi, eventLoggedAt_mono (DY.Trace.append_le t _) hlog⟩
  · by_cases hj' : j < (t.append (TRStE me st)).length
    · obtain rfl : j = t.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj'; omega
      rw [DY.Trace.at?_append t (TRStE me st)] at hat; cases hat; exact absurd rfl hne
    · rw [bksTR_at?_none_of_ge (Nat.le_of_not_lt hj')] at hat; cases hat

private theorem bkNew_append_mk_st {bob : Participant} {tr₀ t : ExecTrace} {par : Nat} {st₀ st : TRState}
    {s : SessionInfo} {dir : KeyDir} {seed salt : DY.Bytes} {n : UInt32} {rIdx : Nat}
    (hle : tr₀ ≤ t) (hpar : (tr₀.at? par : Option TRStEntry) = some ⟨⟨bob, st₀⟩⟩)
    (hs : st₀.sessionInfo bob = st.sessionInfo bob) (h : BkNew bob tr₀ t) :
    BkNew bob tr₀ ((t.append (TREvE (.MessageKey s dir seed salt n rIdx par))).append (TRStE bob st)) := by
  have h1 := bkNew_append_non_st (TREvE (.MessageKey s dir seed salt n rIdx par)) rfl h
  set t₁ := t.append (TREvE (.MessageKey s dir seed salt n rIdx par)) with ht₁
  have hlog : t₁.EventLoggedAt (TREvent.MessageKey s dir seed salt n rIdx par) t.length :=
    COMPOSED.CompTrace.eventLoggedAt_here t _
  intro j st' hj hat
  by_cases hjt : j < t₁.length
  · rw [XplSteps.xat?_le_eq (DY.Trace.append_le t₁ _) hjt] at hat
    obtain ⟨k₀, st₀', hat₀, hs', i, s', dir', seed', salt', n', rIdx', hi, hlog'⟩ := h1 j st' hj hat
    exact ⟨k₀, st₀', hat₀, hs', i, s', dir', seed', salt', n', rIdx', hi,
      eventLoggedAt_mono (DY.Trace.append_le t₁ _) hlog'⟩
  · by_cases hj' : j < (t₁.append (TRStE bob st)).length
    · obtain rfl : j = t₁.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj'; omega
      rw [DY.Trace.at?_append t₁ (TRStE bob st)] at hat; cases hat
      exact ⟨par, st₀, hpar, hs, t.length, s, dir, seed, salt, n, rIdx,
        DY.Trace.length_le _ _ hle, eventLoggedAt_mono (DY.Trace.append_le t₁ _) hlog⟩
    · rw [bksTR_at?_none_of_ge (Nat.le_of_not_lt hj')] at hat; cases hat

/-! ## Protocol Steps via `CompStepWP.TraceWP` -/

private abbrev BkInv (bob : Participant) (tr₀ t : ExecTrace) : Prop := tr₀ ≤ t ∧ BkNew bob tr₀ t

private theorem bkInv_append_non_st {bob : Participant} {tr₀ t : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    (e : E) (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : BkInv bob tr₀ t) : BkInv bob tr₀ (t.append e) :=
  ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le t e), bkNew_append_non_st e hnone h.2⟩

private theorem bkWP_logMessageKeyAndStore {bob : Participant} {tr₀ t : ExecTrace} (me : Participant)
    {s : SessionInfo} {dir : KeyDir} {seed pqSalt : DY.Bytes} {n : UInt32} {rIdx par : Nat} {st st₀ : TRState}
    (hpar : (tr₀.at? par : Option TRStEntry) = some ⟨⟨me, st₀⟩⟩)
    (hs : st₀.sessionInfo me = st.sessionInfo me) :
    TraceWP (BkInv bob tr₀) t (fun _ _ => True)
      (TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) := by
  intro ⟨hle, hbk⟩
  unfold TripleRatchet.logMessageKeyAndStore
  simp only [logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  have hle' : tr₀ ≤ (t.append (TREvE (.MessageKey s dir seed pqSalt n rIdx par))).append (TRStE me st) :=
    DY.Trace.le_trans _ _ _ hle (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))
  refine ⟨⟨hle', ?_⟩, fun _ _ => trivial⟩
  by_cases hme : me = bob
  · subst hme; exact bkNew_append_mk_st hle hpar hs hbk
  · exact bkNew_append_st_ne hme (bkNew_append_non_st (TREvE _) rfl hbk)

private theorem bkWP_ensureReceiverChain {bob : Participant} {tr₀ t : ExecTrace} (st : TRState) (pk : DY.Bytes) :
    TraceWP (BkInv bob tr₀) t (fun _ x => ∀ p : Participant, x.1.sessionInfo p = st.sessionInfo p)
      (TripleRatchet.ensureReceiverChain st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · exact TraceWP.pure _ fun _ => rfl
  · refine TraceWP.bind (Q := fun _ x => ∀ p : Participant, x.1.sessionInfo p = st.sessionInfo p)
      ?_ fun _ ⟨_, _⟩ _ hx => TraceWP.pure _ hx
    sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    exact TraceWP.bind (TraceWP.guardP _) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.genRand 32 (bkInv_append_non_st (RndE 32) rfl)) fun _ _ _ _ =>
      TraceWP.pure _ fun _ => rfl
  · exact TraceWP.failure

theorem bkNew_messageEncrypt {bob : Participant} {tr₀ : ExecTrace} (me : Participant)
    (stateIdx coinsLen pqIdx : Nat) :
    BkNew bob tr₀ ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr₀).2.val :=
  (show TraceWP (BkInv bob tr₀) tr₀ (fun _ _ => True) (TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) by
    unfold TripleRatchet.messageEncrypt
    exact TraceWP.bind (TraceWP.getLocalState_tr me stateIdx) fun _ st _ ⟨ht, hst⟩ =>
      TraceWP.bind (TraceWP.guardP _) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.genRand 32 (bkInv_append_non_st (RndE 32) rfl)) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.genRand coinsLen (bkInv_append_non_st (RndE coinsLen) rfl)) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.sendMessage (bkInv_append_non_st (NetE _) rfl)) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.receiveMessage pqIdx) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ =>
      TraceWP.bind (bkWP_logMessageKeyAndStore (st₀ := st) me (ht ▸ hst) rfl) fun _ _ _ _ =>
      TraceWP.sendMessage (bkInv_append_non_st (NetE _) rfl) |>.weaken fun _ _ _ => trivial)
    ⟨DY.Trace.le_refl tr₀, bkNew_refl bob tr₀⟩ |>.1.2

theorem bkNew_messageEncryptAbort {bob : Participant} {tr₀ : ExecTrace} (me : Participant) (stateIdx : Nat) :
    BkNew bob tr₀ ((TripleRatchet.messageEncryptAbort me stateIdx).run tr₀).2.val :=
  preserves_messageEncryptAbort (fun _ _ => bkNew_append_non_st (RndE _) rfl) me stateIdx tr₀ (bkNew_refl bob tr₀)

theorem bkNew_messageDecrypt {bob : Participant} {tr₀ : ExecTrace} (me : Participant)
    (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) :
    BkNew bob tr₀ ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).2.val :=
  (show TraceWP (BkInv bob tr₀) tr₀ (fun _ _ => True)
      (TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) by
    sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
    refine TraceWP.bind (TraceWP.getLocalState_tr me stateIdx) fun _ st _ ⟨ht, hst⟩ =>
      TraceWP.bind (TraceWP.receiveSignalMsg msgIdx) fun _ msg _ _ =>
      TraceWP.bind (bkWP_ensureReceiverChain st msg.ratchetKey) fun _ ⟨st', c, rat⟩ _ hx => ?_
    dsimp only at hx ⊢
    split
    · split
      · refine TraceWP.bind (TraceWP.sendMessage (bkInv_append_non_st (NetE _) rfl)) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.receiveMessage pqIdx) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.verifyMacAndDecrypt _ _ _ _) fun _ _ _ _ => ?_
        split <;>
        · try refine TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ =>
            TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ => ?_
          exact TraceWP.bind (TraceWP.logSkippedKeys (fun _ _ _ _ _ _ _ => bkInv_append_non_st (TREvE _) rfl)
              _ _ _ _ _ _ _) fun _ _ _ _ =>
            TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ =>
            bkWP_logMessageKeyAndStore me (ht ▸ hst) (hx me).symm
      · exact TraceWP.failure
    · exact TraceWP.failure) ⟨DY.Trace.le_refl tr₀, bkNew_refl bob tr₀⟩ |>.1.2

theorem bkNew_messageDecryptSkipped {bob : Participant} {tr₀ : ExecTrace} (me : Participant)
    (stateIdx msgIdx k pqIdx : Nat) (spqrMsgIdx : UInt32) :
    BkNew bob tr₀ ((TripleRatchet.messageDecryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx).run tr₀).2.val :=
  (show TraceWP (BkInv bob tr₀) tr₀ (fun _ _ => True)
      (TripleRatchet.messageDecryptSkipped me stateIdx msgIdx k pqIdx spqrMsgIdx) by
    unfold TripleRatchet.messageDecryptSkipped
    refine TraceWP.bind (TraceWP.getLocalState_tr me stateIdx) fun _ st _ ⟨ht, hst⟩ =>
      TraceWP.bind (TraceWP.receiveSignalMsg msgIdx) fun _ _ _ _ =>
      TraceWP.bind (TraceWP.getEntry k) fun _ _ _ _ => ?_
    split
    · refine TraceWP.bind (TraceWP.guardP _) fun _ _ _ _ => TraceWP.bind (TraceWP.guardTrace _) fun _ _ _ _ => ?_
      split
      · exact TraceWP.bind (TraceWP.sendMessage (bkInv_append_non_st (NetE _) rfl)) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.receiveMessage pqIdx) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.verifyMacAndDecrypt _ _ _ _) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ =>
          TraceWP.bind (TraceWP.logEvent_tr (bkInv_append_non_st (TREvE _) rfl)) fun _ _ _ _ =>
          bkWP_logMessageKeyAndStore (st₀ := st) me (ht ▸ hst) rfl
      · exact TraceWP.failure
    · exact TraceWP.failure) ⟨DY.Trace.le_refl tr₀, bkNew_refl bob tr₀⟩ |>.1.2

/-- Moves that cannot create a fresh Bob session: all moves except `setup`, `bobStart`, and
`aliceStart` initiated by `bob`. -/
@[expose] def BkMoveKind (bob : Participant) : Move → Prop
  | .setup .. | .bobStart .. => False
  | .aliceStart a .. => a ≠ bob
  | _ => True

private theorem bkNew_next {bob : Participant} {tr : ExecTrace} {m : Move} (hm : BkMoveKind bob m) :
    BkNew bob tr (m.next tr) := by
  let Inv := BkNew bob tr
  have hnet : ∀ t msg, Inv t → Inv (t.append (NetE msg)) := fun _ _ => bkNew_append_non_st (NetE _) rfl
  have hrnd : ∀ t n, Inv t → Inv (t.append (RndE n)) := fun _ _ => bkNew_append_non_st (RndE _) rfl
  have hpqEv : ∀ t ev, Inv t → Inv (t.append (PQEvE ev)) := fun _ _ => bkNew_append_non_st (PQEvE _) rfl
  have htrEv : ∀ t ev, Inv t → Inv (t.append (TREvE ev)) := fun _ _ => bkNew_append_non_st (TREvE _) rfl
  have hcEv : ∀ t ev, Inv t → Inv (t.append (CEvE ev)) := fun _ _ => bkNew_append_non_st (CEvE _) rfl
  have bp : ∀ {α} {x : Traceful α}, BkNew bob tr (x.run tr).2.val →
      BkNew bob tr ((x >>= fun _ => (pure () : Traceful Unit)).run tr).2.val := fun h => by
    rw [XplSteps.xrun_bind_unit]; exact h
  have hq : Symbolic.Proofs.Swarm.Compress.CompPres.NonSetupAppendPres Inv :=
    ⟨fun m => bkNew_append_non_st (NetE m) rfl, fun n => bkNew_append_non_st (RndE n) rfl,
     fun ev _ => bkNew_append_non_st (PQEvE ev) rfl, fun ev _ => bkNew_append_non_st (TREvE ev) rfl⟩
  cases m with
  | setup | bobStart => exact hm.elim
  | aliceStart a b ikIdxA regIdxB bh _ =>
    refine bp ?_
    have h0 : Inv tr := bkNew_refl bob tr
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at a b ikIdxA regIdxB bh tr h0 (hrnd tr 32 h0) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    exact (show Preserves Inv _ from
      Preserves.bind (preserves_genRand hrnd 32) fun _ =>
      Preserves.bind (preserves_sendMessage hnet _) fun _ =>
      Preserves.bind (preserves_sendMessage hnet _) fun _ =>
      Preserves.bind Preserves.traceLength fun _ =>
      Preserves.bind (preserves_logEvent_pq (fun t => hpqEv t _)) fun _ =>
      Preserves.bind (preserves_logEvent_tr (fun t => htrEv t _)) fun _ =>
      Preserves.bind (preserves_logEvent_c (fun t => hcEv t _)) fun _ =>
      preserves_storeLocalState_tr (fun _ => bkNew_append_st_ne hm)) _ (hrnd _ 32 (hrnd tr 32 h0))
  | encrypt me si cl pq _ => exact bp (bkNew_messageEncrypt me si cl pq)
  | encryptAbort me si => exact bp (bkNew_messageEncryptAbort me si)
  | encryptFail me si cl =>
    unfold Move.next Move.act; rw [DY.Traceful.run_bind]; unfold TripleRatchet.traceLength
    rw [DY.Traceful.run_mk]; exact bp (bkNew_messageEncrypt me si cl (tr.length + 3))
  | decrypt me si mi pq sp _ => exact bp (bkNew_messageDecrypt me si mi pq sp)
  | decryptSkipped me si mi k pq sp _ => exact bp (bkNew_messageDecryptSkipped me si mi k pq sp)
  | _ => exact hq.preserves_move_admin _ trivial tr (bkNew_refl bob tr)

/-! ## Move Runs and Block Transport -/

theorem newBobSinfo_refl (bob : Participant) (tr : ExecTrace) : NewBobSinfo bob tr tr :=
  newBobSinfo_of_noNewSt fun _ hj => bksTR_at?_none_of_ge hj

theorem newBobSinfo_trans {bob : Participant} {tr₁ tr₂ tr₃ : ExecTrace} (h₁₂ : tr₁ ≤ tr₂)
    (h₂₃ : tr₂ ≤ tr₃) (h₁ : NewBobSinfo bob tr₁ tr₂) (h₂ : NewBobSinfo bob tr₂ tr₃) :
    NewBobSinfo bob tr₁ tr₃ := by
  intro j st hj hat
  by_cases hj₂ : j < tr₂.length
  · rw [XplSteps.xat?_le_eq h₂₃ hj₂] at hat; exact h₁ j st hj hat
  · obtain ⟨k₁, st₁, hat₁, hcur₁, hs₁⟩ := h₂ j st (Nat.le_of_not_lt hj₂) hat
    by_cases hk₁ : k₁ < tr₁.length
    · rw [XplSteps.xat?_le_eq h₁₂ hk₁] at hat₁
      exact ⟨k₁, st₁, hat₁, isCurrentSnapshot_of_le_of_lt h₁₂ hk₁ hcur₁, hs₁⟩
    · obtain ⟨k₀, st₀, hat₀, hcur₀, hs₀⟩ := h₁ k₁ st₁ (Nat.le_of_not_lt hk₁) hat₁
      exact ⟨k₀, st₀, hat₀, hcur₀, hs₀.trans hs₁⟩

private theorem newBobSinfo_runMoves {bob : Participant} : ∀ (δ : List Move) (tr : ExecTrace),
      (∀ k, TR.MessageKeyCurrentInv (runMoves (δ.take k) tr).1) →
      MovesFrom (fun tr m => NoSessionEffect tr m ∨ BkMoveKind bob m) tr δ →
      NewBobSinfo bob tr (runMoves δ tr).1
  | [], tr, _, _ => newBobSinfo_refl bob tr
  | m :: δ, tr, hinv, ⟨hm, hδ⟩ =>
    newBobSinfo_trans (XplSteps.xrun_le m.act tr) (TR.RecvHistStep2.le_runMoves_fst δ (m.next tr))
      (hm.elim newBobSinfo_of_noSessionEffect fun hk =>
        newBobSinfo_of_bkNew (XplSteps.xrun_le m.act tr) (hinv 1) (bkNew_next hk))
      (newBobSinfo_runMoves δ (m.next tr) (fun k => hinv (k + 1)) hδ)

theorem bks_oneMove {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms₀ δ : List Move} {records records' : Participant → Option HwBytes} {Q : ExecTrace → Move → Prop}
    (hQ : ∀ tr m, Q tr m → NoSessionEffect tr m ∨ BkMoveKind r.bob m) (hrun : ModelRun r (ms₀ ++ δ))
    (hone : OneMove Q (runTraceMoves r ms₀) δ)
    (hrec : ∀ rr', records' r.bob = some (recordBytes rr') → ∃ rr, records r.bob = some (recordBytes rr) ∧
        rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (h : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g (ms₀ ++ δ) records' := by
  refine bks_of_ext ?_ hrec h
  rw [DY.Libsignal.Composed.Refinement.runTrace_append]
  refine newBobSinfo_runMoves δ (runTraceMoves r ms₀) (fun k => ?_) ?_
  · have hm := TR.messageKeyCurrentInv_reachable (hrun.2.2.1.2.2 (ms₀.length + k))
    rwa [List.take_length_add_append, DY.Libsignal.Composed.Refinement.runTrace_append] at hm
  · obtain ⟨pre, m, post, rfl, hpre, hm, hpost⟩ := hone
    have hinv : ∀ tr m, InvisibleNoEffect tr m → NoSessionEffect tr m ∨ BkMoveKind r.bob m := fun _ _ h => Or.inl h.2
    exact (movesFrom_append _ pre (m :: post) _).2
      ⟨movesFrom_mono hinv _ pre hpre, hQ _ m hm, movesFrom_mono hinv _ post hpost⟩

theorem bks_xplBlock_recv {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g gB : Ghost} {ms₀ δ : List Move} {acc blk : List MachineEvent}
    {p : Participant} {records records' : Participant → Option HwBytes}
    (hB : XplBlock interpretation r S who gB ms₀ δ acc blk)
    (hf : DeltaFaithful p (runTraceMoves r ms₀) δ) (hshape : RecvBlockShape blk)
    (hrec : ∀ rr', records' r.bob = some (recordBytes rr') → ∃ rr, records r.bob = some (recordBytes rr) ∧
        rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (h : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g (ms₀ ++ δ) records' :=
  bks_oneMove (fun _ m ⟨_, hrcv, _⟩ =>
    hrcv.elim (fun h' => Or.inr (by cases m <;> first | exact False.elim h' | trivial)) Or.inl)
    hB.run (xplInv_recv hB hf hshape) hrec h

theorem bks_xplBlock_send {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g gB : Ghost} {ms₀ δ : List Move} {acc blk : List MachineEvent}
    {p : Participant} {records records' : Participant → Option HwBytes}
    (hB : XplBlock interpretation r S who gB ms₀ δ acc blk)
    (hf : DeltaFaithful p (runTraceMoves r ms₀) δ) (hshape : SendBlockShape blk)
    (hrec : ∀ rr', records' r.bob = some (recordBytes rr') → ∃ rr, records r.bob = some (recordBytes rr) ∧
        rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (h : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g (ms₀ ++ δ) records' :=
  bks_oneMove (fun _ m ⟨hsnd, _⟩ => Or.inr (by cases m <;> first | exact False.elim hsnd | trivial))
    hB.run (xplInv_send hB hf hshape) hrec h

end Symbolic.Swarm.CREF
