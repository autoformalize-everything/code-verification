/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTRHelpers -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Skipped-Key Provenance Invariant

Proves reachability of the skipped-key provenance invariant `ProvEvTR` and extracts either a
stored provenance state `st_prov` or an initial responder chain witness for every logged
`SkippedKeyStored` event.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace Symbolic.Swarm.CREF.TR.RecvDecStep

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo DRState KeyDir RecvChain findRecvChain setRecvChain
  recvChainFor consumeMessageKey kdfCk chainKeyAt messageVersion x25519LowOrder createChain
  maxForwardJumps u32Max)
open DY.Libsignal.TripleRatchet
open CryptoGames CryptoGames.LibsignalSession
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.FreshSigma hiding TREntry run_bind_snd run_bind_fst
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry run_bind_snd run_bind_fst

section ProvEvTRReachableProof
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_logEvent_bind_snd)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps preserves_aliceStart_honest)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP (preserves_bobStart_tail_at
  preserves_messageEncrypt_at preserves_messageDecrypt_tail_at
  preserves_messageDecryptSkipped_at dhRatchetNextSt dhRatchetNextChain
  run_storeLocalState_tr_snd)

private theorem provEvTR_at_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') (h : ProvEvTR tr)
    {s : SessionInfo} {pk : DY.Bytes} {n : UInt32} {seed : DY.Bytes} {rIdx src i : Nat}
    (hlog : tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i) :
    pk.AttackerKnows tr' ∧
    (∃ (p₁ : Participant) (st₁ : TRState) (j₁ : Nat) (c₁ : RecvChain),
      Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₁ st₁ j₁ tr' ∧
      c₁ ∈ st₁.recv ∧ c₁.ratchetKey = pk ∧ c₁.rIdx = rIdx ∧ st₁.sessionInfo p₁ = s) ∧
    ((∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain) (fresh : Bool) (c₀' : RecvChain),
        Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ src tr' ∧ st₀.sessionInfo p₀ = s ∧
        recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
        consumeMessageKey c₀ n = some (seed, c₀')) ∨
     (∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain),
        Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ src tr' ∧ st₀.sessionInfo p₀ = s ∧
        st₀.initiator = false ∧ c₀ ∈ st₀.recv ∧ c₀.ratchetKey = pk ∧ c₀.rIdx = rIdx ∧
        n < c₀.index)) := by
  obtain ⟨hpk, ⟨p₁, st₁, j₁, c₁, h1, hc1, hrk1, hrIdx1, hs1⟩, hmb⟩ :=
    h s pk n seed rIdx src i hlog
  refine ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hpk,
    ⟨p₁, st₁, j₁, c₁, trStateStoredAt_mono hle h1, hc1, hrk1, hrIdx1, hs1⟩, ?_⟩
  rcases hmb with ⟨p₀, st₀, c₀, fresh, c₀', h0, hs0, hrc, hcons⟩ |
      ⟨p₀, st₀, c₀, h0, hs0, hinit, hc0, hrk0, hrIdx0, hlt⟩
  · exact .inl ⟨p₀, st₀, c₀, fresh, c₀', trStateStoredAt_mono hle h0, hs0, hrc, hcons⟩
  · exact .inr ⟨p₀, st₀, c₀, trStateStoredAt_mono hle h0, hs0, hinit, hc0, hrk0, hrIdx0, hlt⟩

private theorem provEvTR_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {x : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option TREntry) = none)
    (h : ProvEvTR tr) : ProvEvTR (tr.append x) :=
  fun s pk n seed rIdx src i hl =>
    provEvTR_at_mono (Trace.append_le tr x) h (eventLoggedAt_append_other hnone hl)

private theorem provEvTR_append_tr {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s pk n seed rIdx src, ev ≠ TREvent.SkippedKeyStored s pk n seed rIdx src)
    (h : ProvEvTR tr) : ProvEvTR (tr.append (TREvE ev)) :=
  fun s pk n seed rIdx src i hl => provEvTR_at_mono (Trace.append_le tr _) h
    ((eventLoggedAt_append_same hl).elim And.right fun ⟨_, heq⟩ =>
      absurd heq (hev s pk n seed rIdx src))

private theorem consumeMessageKey_skipped_props {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (h : consumeMessageKey c counter = some (seed, c')) {j : Nat}
    (hj : j < counter.toNat - c.index.toNat) :
    (∃ c₀', consumeMessageKey c (c.index + UInt32.ofNat j) =
      some ((kdfCk (chainKeyAt c.chainKey j)).2, c₀')) ∧
    (c.index + UInt32.ofNat j).toNat < c'.index.toNat := by
  unfold consumeMessageKey at h
  split at h; · cases h
  rename_i hlt; split at h; · cases h
  rename_i hjump; split at h; · cases h
  rename_i hne; cases h
  have hlt' : c.index.toNat ≤ counter.toNat := by rw [UInt32.lt_iff_toNat_lt] at hlt; omega
  have hcn : counter.toNat < 2 ^ 32 := counter.toNat_lt
  have hcne : counter.toNat ≠ 4294967295 :=
    fun heq => hne (UInt32.toNat_inj.mp (by rw [heq]; rfl))
  have hjNat : (UInt32.ofNat j).toNat = j :=
    UInt32.toNat_ofNat_of_lt' (by change j < 4294967296; omega)
  have hsum : (c.index + UInt32.ofNat j).toNat = c.index.toNat + j := by
    rw [UInt32.toNat_add, hjNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ¬ (c.index + UInt32.ofNat j < c.index) := by rw [UInt32.lt_iff_toNat_lt, hsum]; omega
  have h2 : ¬ ((c.index + UInt32.ofNat j).toNat - c.index.toNat > maxForwardJumps) := by
    rw [hsum]; have := Nat.le_of_not_gt hjump; omega
  have h3 : ¬ (c.index + UInt32.ofNat j = u32Max) := by
    intro heq; have := congrArg UInt32.toNat heq
    rw [hsum] at this; change c.index.toNat + j = 4294967295 at this; omega
  have hidx : (c.index + UInt32.ofNat j).toNat - c.index.toNat = j := by rw [hsum]; omega
  have h2' : ¬ (j > maxForwardJumps) := hidx ▸ h2
  have hsucc : (counter + 1).toNat = counter.toNat + 1 := by
    rw [UInt32.toNat_add]; change (counter.toNat + 1) % 4294967296 = counter.toNat + 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold consumeMessageKey; simp only [h1, h3, ↓reduceIte, hidx, h2']; exact ⟨_, rfl⟩,
    by dsimp only; rw [hsum, hsucc]; omega⟩

private theorem decTailTr_run (me : Participant) (stH : Nat) (st1 : TRState) (c c' : RecvChain)
    (pk seed pqSalt m spqr' : DY.Bytes) (n : UInt32) (tr : ExecTrace) :
    ((do
      let _ ← logSkippedKeys (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index
        (n.toNat - c.index.toNat)
      let _ ← DY.ProtocolEvent.logEvent (TREvent.Received me st1.peer pk n m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt n
        c.rIdx stH { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } :
      Traceful Nat).run tr).2.val =
      decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n := by
  obtain ⟨hsk1, hsk2⟩ := _root_.Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeys_run
    (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index (n.toNat - c.index.toNat) tr
  rw [run_bind_snd, hsk1, hsk2]; dsimp only
  unfold logMessageKeyAndStore decTailTr
  rw [run_logEvent_bind_snd, run_logEvent_bind_snd]
  exact run_storeLocalState_tr_snd me _ _

private theorem provEvTR_decTailTr_gen {tr : ExecTrace} {me : Participant} {stH : Nat}
    {st1 : TRState} {c c' : RecvChain} {pk seed pqSalt m spqr' : DY.Bytes} {n : UInt32}
    (hEv : ProvEvTR tr) (hpkK : pk.AttackerKnows tr) (hmem : c ∈ st1.recv)
    (hrk : c.ratchetKey = pk) (hcons : consumeMessageKey c n = some (seed, c'))
    (hwit :
      let tr' := decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n
      let st₁_post : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
      tr ≤ tr' →
      Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt me st₁_post
        ((logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index
          (n.toNat - c.index.toNat) tr).length + 2) tr' →
      c' ∈ st₁_post.recv →
      ∀ j, j < n.toNat - c.index.toNat →
        (∃ p₀ st₀ c₀ fresh c₀',
          Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ stH tr' ∧
          st₀.sessionInfo p₀ = st1.sessionInfo me ∧
          recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
          consumeMessageKey c₀ (c.index + UInt32.ofNat j) =
            some ((kdfCk (chainKeyAt c.chainKey j)).2, c₀')) ∨
        (∃ p₀ st₀ c₀,
          Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ stH tr' ∧
          st₀.sessionInfo p₀ = st1.sessionInfo me ∧ st₀.initiator = false ∧
          c₀ ∈ st₀.recv ∧ c₀.ratchetKey = pk ∧ c₀.rIdx = c.rIdx ∧
          c.index + UInt32.ofNat j < c₀.index)) :
    ProvEvTR (decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n) := by
  have hrk' : c'.ratchetKey = pk := (prov_consumeMessageKey_ratchetKey hcons).trans hrk
  have hrIdx' : c'.rIdx = c.rIdx := prov_consumeMessageKey_rIdx hcons
  have hle : tr ≤ decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n := by
    rw [← decTailTr_run]
    exact ((do
      let _ ← logSkippedKeys (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index
        (n.toNat - c.index.toNat)
      let _ ← DY.ProtocolEvent.logEvent (TREvent.Received me st1.peer pk n m)
      logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt n
        c.rIdx stH { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } :
      Traceful Nat).run tr).2.property
  let tr_sk := logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stH c.chainKey c.index
    (n.toNat - c.index.toNat) tr
  let tr_rcv := tr_sk.append (TREvE (TREvent.Received me st1.peer pk n m))
  let tr_mk := tr_rcv.append (TREvE (TREvent.MessageKey (st1.sessionInfo me) .receiver seed
    pqSalt n c.rIdx stH))
  let st₁_post : TRState := { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
  have hlen_mk : tr_mk.length = tr_sk.length + 2 := by
    simp only [tr_mk, tr_rcv, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hst₁ : Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt me st₁_post tr_mk.length
      (decTailTr tr me stH st1 c c' pk seed pqSalt m spqr' n) := by
    unfold decTailTr; exact trStateStoredAt_here _ _ _
  have hc'_mem : c' ∈ st₁_post.recv := List.mem_map.mpr ⟨c, hmem, by simp [hrk, hrk']⟩
  intro s' pk' n' seed' r' src' i hlog
  have hlog' : (tr_mk.append (TRStE me st₁_post)).EventLoggedAt
      (TREvent.SkippedKeyStored s' pk' n' seed' r' src') i := by simpa [decTailTr] using hlog
  rcases eventLoggedAt_append_same (eventLoggedAt_append_other rfl hlog') with
    ⟨_, hlog_rcv⟩ | ⟨_, heq⟩
  · rcases eventLoggedAt_append_same hlog_rcv with ⟨_, hlog_sk⟩ | ⟨_, heq⟩
    · by_cases hi : i < tr.length
      · have hlog0 : tr.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' r' src') i := by
          rw [DY.Trace.EventLoggedAt_eq_1] at hlog_sk ⊢
          rwa [← at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi]
        exact provEvTR_at_mono hle hEv hlog0
      · have hi_lt : i < tr_sk.length := by
          by_contra hge
          have hnone := at?_eq_none_of_le (E := TREntry) tr_sk (Nat.le_of_not_lt hge)
          rw [DY.Trace.EventLoggedAt_eq_1, hnone] at hlog_sk; cases hlog_sk
        have hlen_sk : tr_sk.length = tr.length + (n.toNat - c.index.toNat) :=
          logSkippedKeysTr_length (st1.sessionInfo me) pk c.rIdx stH
            c.chainKey c.index (n.toNat - c.index.toNat) tr
        have hj : i - tr.length < n.toNat - c.index.toNat := by omega
        have hi_eq : i = tr.length + (i - tr.length) := by omega
        have hat := at?_trEntry_logSkippedKeysTr_add (st1.sessionInfo me) pk c.rIdx stH
          c.chainKey c.index (n.toNat - c.index.toNat) tr hj
        rw [DY.Trace.EventLoggedAt_eq_1, hi_eq, hat] at hlog_sk; cases hlog_sk
        exact ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hpkK,
          ⟨me, st₁_post, tr_mk.length, c', hst₁, hc'_mem, hrk', hrIdx', rfl⟩,
          hwit hle (hlen_mk ▸ hst₁) hc'_mem (i - tr.length) hj⟩
    · nomatch heq
  · nomatch heq

private theorem ratchetKey_of_findRecvChain {recv : List RecvChain} {pk : DY.Bytes}
    {c : RecvChain} (h : findRecvChain recv pk = some c) : c.ratchetKey = pk :=
  beq_iff_eq.mp (List.find?_some (p := fun (d : RecvChain) => d.ratchetKey == pk) h)

theorem provEvTR_reachable {tr : ExecTrace} (hreach : tr.Reachable reachability) : ProvEvTR tr := by
  have hO : ∀ {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} {e : E},
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none →
      ProvEvTR t → ProvEvTR (t.append e) := fun hnone h => provEvTR_append_other hnone h
  have hT : ∀ {t : ExecTrace} {ev : TREvent},
      (∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) →
      ProvEvTR t → ProvEvTR (t.append (TREvE ev)) := fun hev h => provEvTR_append_tr hev h
  refine reachability_of_steps ProvEvTR
    (fun _ _ _ _ _ _ _ h => by
      simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?,
        DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h)
    (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
    (fun _ _ _ hsk => hT hsk) ?_ ?_ ?_ ?_ ?_ hreach
  · intro a b idH regB bh t _
    exact preserves_aliceStart_honest (fun _ _ => hO rfl) (fun _ _ => hO rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ => hO rfl)
      (fun _ _ _ _ _ => hT (by rintro _ _ _ _ _ _ ⟨⟩))
      (fun _ _ => hO rfl) (fun _ _ _ => hO rfl) a b idH regB bh t
  · intro b a kh regA mh pqIdx spqrIdx t _ hInv
    refine preserves_bobStart_tail_at b a kh regA mh pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ => hO rfl) (fun _ _ => hO rfl)
      fun sB sS sQ o ikA ek ct keys raw msg seed c' spqr' _ pqSalt m tr_pre
        _ _ _ _ hraw_ak hparse hCons _ _ hle_pre _ _ hInv_pre => ?_
    dsimp only; rw [decTailTr_run]
    let dhs := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32
    let st := Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedSt a (dhPk sB) ikA keys sS
      msg.ratchetKey dhs
    let tr1 := tr_pre.append (PQEvE (.BobDone b a (dhPk sB) ikA (dhPk sS)
      (PQKem.kemPk sQ) (o.map dhPk) ek ct keys))
    let tr2 := tr1.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs)))
    let tr3 := tr2.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
    let tr4 := tr3.append (CEvE (.HandshakeSession (st.sessionInfo b) tr_pre.length))
    have hInv4 : ProvEvTR tr4 := hO rfl (hT (by rintro _ _ _ _ _ _ ⟨⟩)
      (hT (by rintro _ _ _ _ _ _ ⟨⟩) (hO rfl hInv_pre)))
    have hle04 : t ≤ tr4 := Trace.le_trans _ _ _ hle_pre (Trace.le_trans _ _ _ (Trace.append_le tr_pre _)
      (Trace.le_trans _ _ _ (Trace.append_le tr1 _)
        (Trace.le_trans _ _ _ (Trace.append_le tr2 _) (Trace.append_le tr3 _))))
    have hpkK := (attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hraw_ak hparse).1
    let c := Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedChain keys msg.ratchetKey sS
    let childIdx := tr4.length + (msg.counter.toNat - c.index.toNat) + 2
    refine provEvTR_decTailTr_gen hInv4 (DY.Bytes.AttackerKnows_le _ _ _ hle04 hpkK)
      (List.mem_singleton_self _) rfl hCons fun _ hst₁ hc'_mem j hj => ?_
    have hlen_sk : (logSkippedKeysTr (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
        c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr4).length + 2 = childIdx := by
      rw [logSkippedKeysTr_length]
    rw [hlen_sk] at hst₁
    exact .inr ⟨b, { st with recv := setRecvChain st.recv c', spqr := spqr' }, c',
      hst₁, rfl, rfl, hc'_mem,
      prov_consumeMessageKey_ratchetKey hCons, prov_consumeMessageKey_rIdx hCons,
      (consumeMessageKey_skipped_props hCons hj).2⟩
  · intro me stH coinsLen pqIdx t _ _ hInv
    exact preserves_messageEncrypt_at me stH coinsLen pqIdx hInv (fun _ _ => hO rfl)
      (fun _ _ _ => hO rfl) (fun _ _ => hT) fun _ _ _ _ _ _ hInv5 => hO rfl (hO rfl hInv5)
  · intro me stH msgH pqIdx spqrIdx t _ _ hInv
    refine preserves_messageDecrypt_tail_at me stH msgH pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ _ => hO rfl) (fun _ _ hsk _ _ => hT hsk)
      fun st0 st c c' raw msg seed spqr' _ pqSalt m _ tr_t
        hst0 hraw_ak hparse hspec hCons _ _ hle _ _ hInv_t => ?_
    rw [decTailTr_run]
    have hpkK := (attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hraw_ak hparse).1
    have hpkK_t := DY.Bytes.AttackerKnows_le _ _ _ hle hpkK
    rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl, hrc⟩
    · have hrc : recvChainFor st.toDRState msg.ratchetKey = some (c, false) := by
        unfold recvChainFor; rw [hfind]
      exact provEvTR_decTailTr_gen hInv_t hpkK_t (List.mem_of_find?_eq_some hfind)
        (ratchetKey_of_findRecvChain hfind) hCons fun hle_tail _ _ j hj =>
        let ⟨c₀', hc0⟩ := (consumeMessageKey_skipped_props hCons hj).1
        .inl ⟨me, st, c, false, c₀',
          trStateStoredAt_mono (Trace.le_trans _ _ _ hle hle_tail) hst0, rfl, hrc, hc0⟩
    · have hmem : dhRatchetNextChain st0 msg.ratchetKey ∈
          (dhRatchetNextSt st0 msg.ratchetKey (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32)).recv := by
        show _ ∈ (st0.recv ++ [_]).drop ((st0.recv.length + 1) - maxReceiverChains)
        rw [List.drop_append_of_le_length (by change (st0.recv.length + 1) - 5 ≤ st0.recv.length; omega)]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      exact provEvTR_decTailTr_gen hInv_t hpkK_t hmem rfl hCons fun hle_tail _ _ j hj =>
        let ⟨c₀', hc0⟩ := (consumeMessageKey_skipped_props hCons hj).1
        .inl ⟨me, st0, _, true, c₀',
          trStateStoredAt_mono (Trace.le_trans _ _ _ hle hle_tail) hst0, rfl, hrc, hc0⟩
  · intro me stH msgH evH pqIdx spqrIdx t _ _ hInv
    exact preserves_messageDecryptSkipped_at me stH msgH evH pqIdx spqrIdx hInv
      (fun _ _ _ _ _ => hO rfl) (fun _ _ => hT) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInv4 =>
        hO rfl hInv4

end ProvEvTRReachableProof

/-- Every logged `SkippedKeyStored` event arises either from an available provenance state
`st_prov` with `recvSeed st_prov msg₀ = some seed` or from an initial `bobStart` receiver
chain at counter `msg₀.counter < c₀.index`. -/
theorem provEvTR_st_prov_or_bobStart (r₀ : ProtocolSetup) (hwf : ProtocolSetupWF r₀) (ms₁ : List Move)
    (p : Participant) (st₀ : TRState) (stateIdx₀ : Nat) (m : SignalMessage) (msg₀ : TRSignalMsg)
    (pk seed : DY.Bytes) (rIdx srcIdx skIdx : Nat) (hRun : ModelRun r₀ ms₁)
    (hst₀ : ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀)
    (hlog : (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx)
      skIdx)
    (hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter) :
    (∃ (st_prov : TRState) (k_own : DY.Bytes), st_prov ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
      (st_prov.peerIk = st₀.peerIk ∧ st_prov.myIk = st₀.myIk) ∧
      (∀ msg, msg.version = messageVersion → msg.ratchetKey = pk → msg.counter = msg₀.counter →
        recvSeed st_prov msg = some seed) ∧
      k_own = ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∧
      k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st_prov msg₀ ∧
      st_prov.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      st_prov.myIk.AttackerKnows (runTraceMoves r₀ ms₁)) ∨
    (∃ (p₀ : Participant) (st₀_src : TRState) (c₀ : RecvChain) (k_own : DY.Bytes),
      Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀_src srcIdx (runTraceMoves r₀ ms₁) ∧
      st₀_src ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
      (st₀_src.peerIk = st₀.peerIk ∧ st₀_src.myIk = st₀.myIk) ∧
      st₀_src.sessionInfo p₀ = st₀.sessionInfo p ∧ st₀_src.initiator = false ∧
      c₀ ∈ st₀_src.recv ∧ c₀.ratchetKey = pk ∧ c₀.rIdx = rIdx ∧ msg₀.counter < c₀.index ∧
      k_own = ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∧
      k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀_src msg₀ ∧
      st₀_src.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      st₀_src.myIk.AttackerKnows (runTraceMoves r₀ ms₁)) := by
  obtain ⟨_, _, hProvMB⟩ :=
    provEvTR_reachable hRun.2.2.1.1 (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed
      rIdx srcIdx skIdx hlog
  have hst₀_at := at?_eq_some_of_getLocalState_some hst₀
  have hst₀_avail := Symbolic.Swarm.CREF.TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms₁ hst₀_at
  have hik₀ := ikShapeTR_of_trStateStoredAt hRun hst₀_at
  let k_own : DY.Bytes :=
    ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  have hcomm : ∀ {p₀ : Participant} {st₀_src : TRState},
      Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀_src srcIdx (runTraceMoves r₀ ms₁) →
      st₀_src.sessionInfo p₀ = st₀.sessionInfo p →
      st₀_src ∈ availableStates r₀ (runTraceMoves r₀ ms₁) ∧
      (st₀_src.peerIk = st₀.peerIk ∧ st₀_src.myIk = st₀.myIk) ∧
      k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀_src msg₀ ∧
      st₀_src.peerIk.AttackerKnows (runTraceMoves r₀ ms₁) ∧
      st₀_src.myIk.AttackerKnows (runTraceMoves r₀ ms₁) := by
    intro p₀ st₀_src hst_at hsinfo
    obtain ⟨hIkEq, hPeerK, hMyK⟩ := ik_eq_and_known_of_ikShapeTR r₀ (runTraceMoves r₀ ms₁) hwf
      (ikShapeTR_of_trStateStoredAt hRun hst_at) hik₀ hsinfo
    exact ⟨Symbolic.Swarm.CREF.TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms₁ hst_at,
      ⟨hIkEq.1, hIkEq.2.1⟩,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hst₀_avail, by rw [hIkEq.2.2]; exact beq_self_eq_true _⟩),
      hPeerK, hMyK⟩
  rcases hProvMB with
    ⟨p₀, st₀_src, c₀, fresh, c₀', hst_at, hsinfo, hrc₀, hcons₀⟩ |
    ⟨p₀, st₀_src, c₀, hst_at, hsinfo, hinit_false, hc₀, hc₀_rk, hc₀_rIdx, hlt⟩
  · obtain ⟨havail, hik, hk_own, hPeerK, hMyK⟩ := hcomm hst_at hsinfo
    exact .inl ⟨st₀_src, k_own, havail, hik, fun msg hver hrk hctr => by
        unfold recvSeed; simp only [hver, ↓reduceIte, hrk, hrc₀, hctr.trans hctr₀, hcons₀, Option.map],
      rfl, hk_own, hPeerK, hMyK⟩
  · obtain ⟨havail, hik, hk_own, hPeerK, hMyK⟩ := hcomm hst_at hsinfo
    exact .inr ⟨p₀, st₀_src, c₀, k_own, hst_at, havail, hik, hsinfo, hinit_false,
      hc₀, hc₀_rk, hc₀_rIdx, hctr₀.symm ▸ hlt, rfl, hk_own, hPeerK, hMyK⟩

end Symbolic.Swarm.CREF.TR.RecvDecStep
