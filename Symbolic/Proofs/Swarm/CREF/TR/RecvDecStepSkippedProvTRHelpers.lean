/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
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
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Skipped-Key Provenance Helper Invariants

Defines `ProvEvTR`, `InstallWitnessTR`, and `IkShapeTR` and proves their preservation across
reachable composed protocol traces.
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
  recvChainFor consumeMessageKey kdfCk x25519LowOrder createChain)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (serializedIk)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.TR.FreshSigma
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry
open Symbolic.Proofs.DyWP.CompStepWP
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

def HasRegisteredIk (tr : ExecTrace) (p : Participant) (ikPk : DY.Bytes) : Prop :=
  ∃ vk honest j,
    tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p ikPk vk honest) j

theorem HasRegisteredIk.mono {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂)
    {p : Participant} {ikPk : DY.Bytes}
    (h : HasRegisteredIk tr₁ p ikPk) : HasRegisteredIk tr₂ p ikPk := by
  obtain ⟨vk, honest, j, hev⟩ := h
  exact ⟨vk, honest, j, Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_mono hle hev⟩

def IkShapeTR (_r₀ : ProtocolSetup) (tr : ExecTrace) (p : Participant) (st : TRState) : Prop :=
  st.peerIk.AttackerKnows tr ∧ st.myIk.AttackerKnows tr ∧
  (∀ p' ik₁ ik₂, HasRegisteredIk tr p' ik₁ → HasRegisteredIk tr p' ik₂ → ik₁ = ik₂) ∧
  (∃ ikMe, HasRegisteredIk tr p ikMe ∧ st.myIk = serializedIk ikMe) ∧
  (∃ ikPeer, HasRegisteredIk tr st.peer ikPeer ∧ st.peerIk = serializedIk ikPeer)

theorem ik_eq_and_known_of_ikShapeTR (r₀ : ProtocolSetup) (tr : ExecTrace)
    (_hwf : ProtocolSetupWF r₀) {p₁ p₂ : Participant} {st₁ st₂ : TRState}
    (h₁ : IkShapeTR r₀ tr p₁ st₁) (h₂ : IkShapeTR r₀ tr p₂ st₂)
    (hsinfo : st₁.sessionInfo p₁ = st₂.sessionInfo p₂) :
    (st₁.peerIk = st₂.peerIk ∧ st₁.myIk = st₂.myIk ∧ st₂.initiator = st₁.initiator) ∧
    st₁.peerIk.AttackerKnows tr ∧ st₁.myIk.AttackerKnows tr := by
  have hp : p₁ = p₂ := congrArg SessionInfo.me hsinfo
  have hpeer : st₁.peer = st₂.peer := congrArg SessionInfo.peer hsinfo
  have hinit : st₁.initiator = st₂.initiator := congrArg SessionInfo.initiator hsinfo
  obtain ⟨hPeerK, hMyK, hUniq, ⟨ikMe₁, hMe₁, hmy₁⟩, ⟨ikPeer₁, hPeer₁, hpeer₁⟩⟩ := h₁
  obtain ⟨_, _, _, ⟨ikMe₂, hMe₂, hmy₂⟩, ⟨ikPeer₂, hPeer₂, hpeer₂⟩⟩ := h₂
  have hikMe := hUniq p₁ ikMe₁ ikMe₂ hMe₁ (hp ▸ hMe₂)
  have hikPeer := hUniq st₁.peer ikPeer₁ ikPeer₂ hPeer₁ (hpeer ▸ hPeer₂)
  exact ⟨⟨hpeer₁.trans (hikPeer ▸ hpeer₂.symm), hmy₁.trans (hikMe ▸ hmy₂.symm), hinit.symm⟩,
    hPeerK, hMyK⟩

theorem prov_consumeMessageKey_ratchetKey {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c n = some (seed, c')) : c'.ratchetKey = c.ratchetKey := by
  unfold consumeMessageKey at h; repeat (split at h; · cases h)
  cases h; rfl

theorem prov_consumeMessageKey_rIdx {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c n = some (seed, c')) : c'.rIdx = c.rIdx := by
  unfold consumeMessageKey at h; repeat (split at h; · cases h)
  cases h; rfl

@[expose] def ProvEvTR (tr : ExecTrace) : Prop :=
  ∀ s pk n seed rIdx src i,
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    pk.AttackerKnows tr ∧
    (∃ (p₁ : Participant) (st₁ : TRState) (j₁ : Nat) (c₁ : RecvChain),
      Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₁ st₁ j₁ tr ∧
      c₁ ∈ st₁.recv ∧ c₁.ratchetKey = pk ∧ c₁.rIdx = rIdx ∧ st₁.sessionInfo p₁ = s) ∧
    ((∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain) (fresh : Bool) (c₀' : RecvChain),
        Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ src tr ∧ st₀.sessionInfo p₀ = s ∧
        recvChainFor st₀.toDRState pk = some (c₀, fresh) ∧
        consumeMessageKey c₀ n = some (seed, c₀')) ∨
     (∃ (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain),
        Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p₀ st₀ src tr ∧ st₀.sessionInfo p₀ = s ∧
        st₀.initiator = false ∧ c₀ ∈ st₀.recv ∧ c₀.ratchetKey = pk ∧ c₀.rIdx = rIdx ∧
        n < c₀.index))

/-! ## `InstallWitnessTR` Reachability Proof -/

section InstallWitnessTRProof
open Symbolic.Swarm.COMPOSED.CompTrace (trStateStoredAt_mono trStateStoredAt_here
  trStateStoredAt_append_other trStateStoredAt_append_same)

private def HasInstallOnTR (tr : ExecTrace) (rk : DY.Bytes) : Prop :=
  ∃ p H j, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p H j tr ∧
    ∃ rk1, H.rk = (createChain rk1 rk H.dhs).1 ∧ ∃ c₁ ∈ H.recv, c₁.ratchetKey = rk

private theorem HasInstallOnTR.mono {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {rk : DY.Bytes}
    (h : HasInstallOnTR tr₁ rk) : HasInstallOnTR tr₂ rk := by
  obtain ⟨p, H, j, hst, rk1, hrk, c₁, hc₁, hcrk⟩ := h
  exact ⟨p, H, j, trStateStoredAt_mono hle hst, rk1, hrk, c₁, hc₁, hcrk⟩

private def TraceInstallInvTR (tr : ExecTrace) : Prop :=
  ∀ p st i, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st i tr →
    ∀ c ∈ st.recv, HasInstallOnTR tr c.ratchetKey

private theorem traceInstallInvTR_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (h : TraceInstallInvTR tr) : TraceInstallInvTR (tr.append e) :=
  fun p st i hst c hc =>
    (h p st i (trStateStoredAt_append_other hnone_st hst) c hc).mono (Trace.append_le tr e)

private theorem traceInstallInvTR_append_st {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : ∀ c ∈ st₀.recv,
      HasInstallOnTR tr c.ratchetKey ∨ ∃ rk1, st₀.rk = (createChain rk1 c.ratchetKey st₀.dhs).1)
    (h : TraceInstallInvTR tr) : TraceInstallInvTR (tr.append (⟨⟨p₀, st₀⟩⟩ : StEntry)) := by
  have hle := Trace.append_le tr (⟨⟨p₀, st₀⟩⟩ : StEntry)
  intro p st i hst c hc
  rcases trStateStoredAt_append_same hst with ⟨_, hst⟩ | ⟨_, rfl, rfl⟩
  · exact (h p st i hst c hc).mono hle
  · exact (hst₀ c hc).elim (fun hold => hold.mono hle)
      (fun ⟨rk1, hrk⟩ => ⟨p₀, st₀, tr.length, trStateStoredAt_here tr p₀ st₀, rk1, hrk, c, hc, rfl⟩)

private theorem setRecvChain_ratchetKey_mem {recv : List RecvChain} {c' d : RecvChain}
    (hc' : c'.ratchetKey ∈ recv.map RecvChain.ratchetKey) (hd : d ∈ setRecvChain recv c') :
    d.ratchetKey ∈ recv.map RecvChain.ratchetKey := by
  unfold setRecvChain at hd; obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hd
  split at heq <;> subst heq <;> [exact hc'; exact List.mem_map_of_mem hc₀]

private theorem traceInstallInvTR_reachable {tr : ExecTrace}
    (hreach : tr.Reachable reachability) : TraceInstallInvTR tr := by
  have hO : ∀ {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} {e : E},
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none →
      TraceInstallInvTR t → TraceInstallInvTR (t.append e) :=
    fun hnone h => traceInstallInvTR_append_other hnone h
  have hSk : ∀ s pk rIdx src k ck n t, TraceInstallInvTR t →
      TraceInstallInvTR ((logSkippedKeys s pk rIdx src ck n k).run t).2.val :=
    fun s pk rIdx src k ck n t h => logSkippedKeys_preserves (P := fun _ _ => True)
      (fun _ _ => trivial) (fun _ => trivial) (fun _ => hO rfl) s pk rIdx src k ck n t trivial h
  refine reachability_of_steps TraceInstallInvTR
    (fun _ _ _ hst => by
      simp only [Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt, DY.Trace.at?,
        DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at hst)
    (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
    (fun _ _ _ _ => hO rfl) ?_ ?_ ?_ ?_ ?_ hreach
  · intro a b idH regB bh t _ hInv
    refine preserves_aliceStart_at a b idH regB bh hInv (hO rfl hInv)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    refine traceInstallInvTR_append_st (fun c hc => ?_)
      (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl hInv))))))))
    change c ∈ [_] at hc; rw [List.mem_singleton] at hc; subst hc
    exact .inr ⟨_, rfl⟩
  · intro b a kh regA mh pqIdx spqrIdx t _ hInv
    refine preserves_bobStart_at b a kh regA mh pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl) (fun _ _ => hO rfl)
      fun sB sS sQ o ikA ek ct keys _ msg seed c' spqr' _ _ _ tr_pre
        _ _ _ _ hCons _ _ _ _ _ _ _ _ _ hInv4 => ?_
    refine ⟨hSk _ _ _ _ _ _ _ _ hInv4, fun hInv7 => traceInstallInvTR_append_st (fun d hd => ?_) hInv7⟩
    have hc_mem : Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedChain
        keys msg.ratchetKey sS ∈
        (Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.bobRatchetedSt a (dhPk sB) ikA keys sS
          msg.ratchetKey (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32)).recv :=
      List.mem_singleton_self _
    obtain ⟨c₀, hc₀, hrk_eq⟩ := List.mem_map.mp (setRecvChain_ratchetKey_mem
      ((prov_consumeMessageKey_ratchetKey hCons) ▸ List.mem_map_of_mem hc_mem) hd)
    change c₀ ∈ [_] at hc₀; rw [List.mem_singleton] at hc₀; subst hc₀
    exact .inr ⟨(createChain keys.rk msg.ratchetKey sS).1, by
      rw [← hrk_eq]; rfl⟩
  · intro me stH coinsLen pqIdx t _ _ hInv
    refine preserves_messageEncrypt_at me stH coinsLen pqIdx hInv (fun _ _ => hO rfl)
      (fun _ _ _ => hO rfl) (fun _ _ _ => hO rfl) fun st _ hst _ hle03 hle35 hInv5 => ?_
    have hle05 := Trace.le_trans _ _ _ hle03 hle35
    exact hO rfl (traceInstallInvTR_append_st (fun c hc => .inl ((hInv me st stH hst c hc).mono hle05)) hInv5)
  · intro me stH msgH pqIdx spqrIdx t _ _ hInv
    refine preserves_messageDecrypt_at me stH msgH pqIdx spqrIdx hInv (hO rfl)
      (fun _ _ _ _ _ _ => hO rfl) (fun _ _ _ => hO rfl)
      fun st0 st c c' _ msg _ _ _ _ _ _ tr_t hst0 _ _ hspec hCons _ _ hle _ _ hle_t7 _ hInv_t => ?_
    have hle07 := Trace.le_trans _ _ _ hle hle_t7
    refine ⟨hSk _ _ _ _ _ _ _ _ hInv_t, fun hInv7 => traceInstallInvTR_append_st (fun d hd => ?_) hInv7⟩
    rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl⟩
    · have hc_mem : c ∈ st.recv := List.mem_of_find?_eq_some hfind
      obtain ⟨c₀, hc₀, hrk_eq⟩ := List.mem_map.mp (setRecvChain_ratchetKey_mem
        ((prov_consumeMessageKey_ratchetKey hCons) ▸ List.mem_map_of_mem hc_mem) hd)
      exact .inl ((hrk_eq ▸ hInv me st stH hst0 c₀ hc₀).mono hle07)
    · have hc_mem : dhRatchetNextChain st0 msg.ratchetKey ∈
          (dhRatchetNextSt st0 msg.ratchetKey (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32)).recv := by
        show _ ∈ (st0.recv ++ [_]).drop ((st0.recv.length + 1) - maxReceiverChains)
        rw [List.drop_append_of_le_length (by change (st0.recv.length + 1) - 5 ≤ st0.recv.length; omega)]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨c₀, hc₀, hrk_eq⟩ := List.mem_map.mp (setRecvChain_ratchetKey_mem
        ((prov_consumeMessageKey_ratchetKey hCons) ▸ List.mem_map_of_mem hc_mem) hd)
      rcases List.mem_append.mp (List.mem_of_mem_drop hc₀) with hold | hnew
      · exact .inl ((hrk_eq ▸ hInv me st0 stH hst0 c₀ hold).mono hle07)
      · rw [List.mem_singleton] at hnew; subst hnew
        exact .inr ⟨(createChain st0.rk msg.ratchetKey st0.dhs).1, by rw [← hrk_eq]⟩
  · intro me stH msgH evH pqIdx spqrIdx t _ _ hInv
    refine preserves_messageDecryptSkipped_at me stH msgH evH pqIdx spqrIdx hInv
      (fun _ _ _ _ _ => hO rfl) (fun _ _ _ => hO rfl)
      fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hInv4 =>
        traceInstallInvTR_append_st (fun c hc => .inl ((hInv me st stH hst c hc).mono hle04)) hInv4

theorem stateStoredAt_of_mem_availableStates_tr (r₀ : ProtocolSetup) (ms : List Move)
    {st : TRState} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    ∃ p j, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st j (runTraceMoves r₀ ms) := by
  unfold availableStates at hst; obtain ⟨⟨p, _⟩, hls, rfl⟩ := List.mem_map.mp hst
  unfold storedStates DY.ExecTrace.getLocalStateAt at hls
  obtain ⟨j, _, hj_map⟩ := List.mem_filterMap.mp hls
  rw [Option.map_eq_some_iff] at hj_map; obtain ⟨⟨⟨p', _⟩⟩, hat, hls_eq⟩ := hj_map
  injection hls_eq with hp hst_eq; subst hp hst_eq; exact ⟨p', j, hat⟩

theorem installWitnessTR_of_reachable (r₀ : ProtocolSetup) (ms : List Move)
    (hreach : (runTraceMoves r₀ ms).Reachable reachability) :
    ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), ∀ c ∈ st.recv,
    ∃ H ∈ availableStates r₀ (runTraceMoves r₀ ms), ∃ rk1,
      H.rk = (createChain rk1 c.ratchetKey H.dhs).1 ∧
      ∃ c₁ ∈ H.recv, c₁.ratchetKey = c.ratchetKey := fun st hst c hc => by
  obtain ⟨p, i, hst_at⟩ := stateStoredAt_of_mem_availableStates_tr r₀ ms hst
  obtain ⟨_, H, _, hH_at, rk1, hrk, c₁, hc₁, hcrk⟩ :=
    traceInstallInvTR_reachable hreach p st i hst_at c hc
  exact ⟨H, Symbolic.Swarm.CREF.TR.G1.mem_availableStates_of_trStateStoredAt r₀ ms hH_at,
    rk1, hrk, c₁, hc₁, hcrk⟩
end InstallWitnessTRProof

/-! ## `IkShapeTR` Reachability Proof -/

section IkShapeTRProof
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves PQXDHStoredAt PQXDHEntry PQXDHStEntry PQStE PQEvE
  NetE RndE TRStE TREvE CEvE eventLoggedAt_mono eventLoggedAt_append_other eventLoggedAt_append_same
  eventLoggedAt_here pqxdhStoredAt_append_other pqxdhStoredAt_append_same trStateStoredAt_mono
  trStateStoredAt_append_other trStateStoredAt_append_same bind_bobHandshake_at
  bind_receiveMessage_at run_genRand_bind_snd composed_reachable_induction)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedSt bobRatchetedChain
  bind_ensureReceiverChain_bobInitSt bind_verifyMacAndDecrypt_at run_logSkippedKeys_bind_snd)
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_logEvent_bind_snd run_sendMessage_bind_snd
  run_logMessageKeyAndStore_snd)

private theorem not_hasRegisteredIk_of_not_isRegisteredB {tr : ExecTrace} {p : Participant}
    (h : (!DY.Libsignal.PQXDH.isRegisteredB tr p) = true) {ikPk : DY.Bytes}
    (hreg : HasRegisteredIk tr p ikPk) : False := by
  obtain ⟨vk, honest, j, hev⟩ := hreg
  rw [DY.Trace.EventLoggedAt_eq_1] at hev
  have hj_lt : j < tr.length := by
    have h1 := Trace.at?_eq_some_implies_length_le (EntryT := PQXDHEntry) tr j
    change (tr.at? j : Option PQXDHEntry) = _ at hev; rwa [hev] at h1
  have hfalse : DY.Libsignal.PQXDH.isRegisteredB tr p = false :=
    Bool.eq_false_iff.mpr (by simpa using h)
  unfold DY.Libsignal.PQXDH.isRegisteredB at hfalse
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false] at hfalse
  have hj_all := hfalse j (List.mem_range.mpr hj_lt)
  change (tr.at? j : Option PQXDHEntry) = _ at hev; rw [hev] at hj_all
  simp [beq_self_eq_true] at hj_all

private theorem serializedIk_attackerKnows {tr : ExecTrace} {ikPk : DY.Bytes}
    (h : ikPk.AttackerKnows tr) : (serializedIk ikPk).AttackerKnows tr :=
  Concat.attacker_knows_concat _ _ tr (Literal.attacker_knows_literalToBytes _ tr) h

private structure TraceIkInv (tr : ExecTrace) : Prop where
  regUniq : ∀ p ik₁ ik₂, HasRegisteredIk tr p ik₁ → HasRegisteredIk tr p ik₂ → ik₁ = ik₂
  regKnows : ∀ p ikPk, HasRegisteredIk tr p ikPk → ikPk.AttackerKnows tr
  pqxIdReg : ∀ p st j, PQXDHStoredAt tr p st j → st.kind = .identity → HasRegisteredIk tr p (dhPk st.sk)
  trStOK : ∀ p st j, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st j tr →
    (∃ ikMe, HasRegisteredIk tr p ikMe ∧ st.myIk = serializedIk ikMe) ∧
    (∃ ikPeer, HasRegisteredIk tr st.peer ikPeer ∧ st.peerIk = serializedIk ikPeer)

private theorem traceIkInv_nil : TraceIkInv Trace.nil where
  regUniq := fun _ _ _ ⟨_, _, _, h⟩ _ => by
    simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt,
      ↓reduceDIte, reduceCtorEq] at h
  regKnows := fun _ _ ⟨_, _, _, h⟩ => by
    simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt,
      ↓reduceDIte, reduceCtorEq] at h
  pqxIdReg := fun _ _ _ h _ => by
    simp only [PQXDHStoredAt, DY.Trace.at?, DY.Trace.nil_length_not_lt,
      ↓reduceDIte, reduceCtorEq] at h
  trStOK := fun _ _ _ h => by
    simp only [Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt, DY.Trace.at?,
      DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h

private theorem hasRegisteredIk_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    {p : Participant} {ikPk : DY.Bytes} :
    HasRegisteredIk (tr.append e) p ikPk → HasRegisteredIk tr p ikPk
  | ⟨vk, honest, j, hev⟩ => ⟨vk, honest, j, eventLoggedAt_append_other hnone hev⟩

private theorem hasRegisteredIk_append_nonReg {tr : ExecTrace}
    {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hne : ∀ p ikPk vk honest, ev ≠ .IdentityRegistered p ikPk vk honest)
    {p : Participant} {ikPk : DY.Bytes} (h : HasRegisteredIk (tr.append (PQEvE ev)) p ikPk) :
    HasRegisteredIk tr p ikPk := by
  obtain ⟨vk, honest, j, hev⟩ := h
  rcases eventLoggedAt_append_same hev with ⟨_, hev⟩ | ⟨_, heq⟩
  · exact ⟨vk, honest, j, hev⟩
  · exact False.elim (hne p ikPk vk honest heq)

private theorem traceIkInv_step {tr tr' : ExecTrace} (hle : tr ≤ tr') (h : TraceIkInv tr)
    (hreg : ∀ p ik', HasRegisteredIk tr' p ik' → HasRegisteredIk tr p ik')
    (hpq : ∀ p st j, PQXDHStoredAt tr' p st j → st.kind = .identity → HasRegisteredIk tr' p (dhPk st.sk))
    (htr : ∀ p st j, Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st j tr' →
      (∃ ikMe, HasRegisteredIk tr' p ikMe ∧ st.myIk = serializedIk ikMe) ∧
      (∃ ikPeer, HasRegisteredIk tr' st.peer ikPeer ∧ st.peerIk = serializedIk ikPeer)) :
    TraceIkInv tr' where
  regUniq p ik₁ ik₂ h₁ h₂ := h.regUniq p ik₁ ik₂ (hreg p ik₁ h₁) (hreg p ik₂ h₂)
  regKnows p ikPk hr := DY.Bytes.AttackerKnows_le _ _ _ hle (h.regKnows p ikPk (hreg p ikPk hr))
  pqxIdReg := hpq
  trStOK := htr

private theorem ikO {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none := by rfl)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none := by rfl)
    (h3 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none := by rfl)
    (h : TraceIkInv tr) : TraceIkInv (tr.append e) :=
  traceIkInv_step (Trace.append_le tr e) h (fun _ _ => hasRegisteredIk_append_other h1)
    (fun p st j hst hk => (h.pqxIdReg p st j (pqxdhStoredAt_append_other h2 hst) hk).mono (Trace.append_le tr e))
    (fun p st j hst =>
      let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := h.trStOK p st j (trStateStoredAt_append_other h3 hst)
      ⟨⟨ikM, hM.mono (Trace.append_le tr e), hm⟩, ⟨ikP, hP.mono (Trace.append_le tr e), hp⟩⟩)

private theorem traceIkInv_append_pqEv_nonReg {tr : ExecTrace}
    {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hne : ∀ p ikPk vk honest, ev ≠ .IdentityRegistered p ikPk vk honest)
    (h : TraceIkInv tr) : TraceIkInv (tr.append (PQEvE ev)) :=
  traceIkInv_step (Trace.append_le tr _) h (fun _ _ => hasRegisteredIk_append_nonReg hne)
    (fun p st j hst hk => (h.pqxIdReg p st j (pqxdhStoredAt_append_other rfl hst) hk).mono (Trace.append_le tr _))
    (fun p st j hst =>
      let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := h.trStOK p st j (trStateStoredAt_append_other rfl hst)
      ⟨⟨ikM, hM.mono (Trace.append_le tr _), hm⟩, ⟨ikP, hP.mono (Trace.append_le tr _), hp⟩⟩)

private theorem traceIkInv_append_pqSt_nonId {tr : ExecTrace} {p₀ : Participant}
    {st₀ : DY.Libsignal.PQXDH.PQXDHState} (hne : st₀.kind ≠ .identity)
    (h : TraceIkInv tr) : TraceIkInv (tr.append (PQStE p₀ st₀)) :=
  traceIkInv_step (Trace.append_le tr _) h (fun _ _ => hasRegisteredIk_append_other rfl)
    (fun p st j hst hk => (pqxdhStoredAt_append_same hst).elim
      (fun ⟨_, h0⟩ => (h.pqxIdReg p st j h0 hk).mono (Trace.append_le tr _))
      (fun ⟨_, _, hst_eq⟩ => False.elim (hne (hst_eq ▸ hk))))
    (fun p st j hst =>
      let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := h.trStOK p st j (trStateStoredAt_append_other rfl hst)
      ⟨⟨ikM, hM.mono (Trace.append_le tr _), hm⟩, ⟨ikP, hP.mono (Trace.append_le tr _), hp⟩⟩)

private theorem traceIkInv_append_trSt {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hst₀ : (∃ ikMe, HasRegisteredIk tr p₀ ikMe ∧ st₀.myIk = serializedIk ikMe) ∧
            (∃ ikPeer, HasRegisteredIk tr st₀.peer ikPeer ∧ st₀.peerIk = serializedIk ikPeer))
    (h : TraceIkInv tr) : TraceIkInv (tr.append (TRStE p₀ st₀)) :=
  traceIkInv_step (Trace.append_le tr _) h (fun _ _ => hasRegisteredIk_append_other rfl)
    (fun p st j hst hk => (h.pqxIdReg p st j (pqxdhStoredAt_append_other rfl hst) hk).mono (Trace.append_le tr _))
    (fun p st j hst => (trStateStoredAt_append_same hst).elim
      (fun ⟨_, h0⟩ =>
        let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := h.trStOK p st j h0
        ⟨⟨ikM, hM.mono (Trace.append_le tr _), hm⟩, ⟨ikP, hP.mono (Trace.append_le tr _), hp⟩⟩)
      (fun ⟨_, hp_eq, hst_eq⟩ => by
        subst hp_eq hst_eq
        obtain ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := hst₀
        exact ⟨⟨ikM, hM.mono (Trace.append_le tr _), hm⟩, ⟨ikP, hP.mono (Trace.append_le tr _), hp⟩⟩))

private theorem traceIkInv_of_reg_ext {tr₀ tr' : ExecTrace} {p : Participant} {ikNew : DY.Bytes}
    (hle : tr₀ ≤ tr') (hInv₀ : TraceIkInv tr₀)
    (hguard : (!DY.Libsignal.PQXDH.isRegisteredB tr₀ p) = true)
    (hknows : ikNew.AttackerKnows tr')
    (hreg_iff : ∀ p' ik', HasRegisteredIk tr' p' ik' →
      HasRegisteredIk tr₀ p' ik' ∨ (p' = p ∧ ik' = ikNew))
    (hpq : ∀ p' st j, PQXDHStoredAt tr' p' st j → st.kind = .identity →
      HasRegisteredIk tr' p' (dhPk st.sk))
    (htr : NoNewTRStore tr₀ tr') : TraceIkInv tr' where
  regUniq p' ik₁ ik₂ h₁ h₂ := by
    rcases hreg_iff p' ik₁ h₁ with h10 | ⟨rfl, rfl⟩ <;> rcases hreg_iff p' ik₂ h₂ with h20 | ⟨hp2, rfl⟩
    · exact hInv₀.regUniq p' ik₁ ik₂ h10 h20
    · subst hp2; exact False.elim (not_hasRegisteredIk_of_not_isRegisteredB hguard h10)
    · exact False.elim (not_hasRegisteredIk_of_not_isRegisteredB hguard h20)
    · rfl
  regKnows p' ikPk hr := by
    rcases hreg_iff p' ikPk hr with h0 | ⟨_, rfl⟩
    · exact DY.Bytes.AttackerKnows_le _ _ _ hle (hInv₀.regKnows p' ikPk h0)
    · exact hknows
  pqxIdReg := hpq
  trStOK p' st j hst :=
    let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := hInv₀.trStOK p' st j (htr p' st j hst)
    ⟨⟨ikM, hM.mono hle, hm⟩, ⟨ikP, hP.mono hle, hp⟩⟩

private theorem bind_guardOnTrace_ik {Inv : ExecTrace → Prop} {α : Type}
    (p : ExecTrace → Bool) {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : p tr = true → Inv ((f ()).run tr).2.val) :
    Inv (((DY.Libsignal.PQXDH.guardTrace p >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.guardTrace
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd, Traceful.run_mk]; dsimp only
  by_cases hp : p tr = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hp h]; exact hf hp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hp]; exact hInv

private theorem ikInv_registerIdentity (p : Participant) :
    Preserves TraceIkInv (DY.Libsignal.PQXDH.registerIdentity p) := by
  intro tr₀ hInv₀; unfold DY.Libsignal.PQXDH.registerIdentity
  refine bind_guardOnTrace_ik _ tr₀ hInv₀ fun hguard => ?_
  rw [run_genRand_bind_snd]
  let ik := Symbolic.Swarm.COMPOSED.CompTrace.mkRand tr₀.length 32
  let tr₁ := tr₀.append (RndE 32)
  let ev := DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p (dhPk ik) (DY.Signature.vk ik) true
  let tr₂ := tr₁.append (PQEvE ev); let tr₃ := tr₂.append (NetE (dhPk ik))
  let tr₄ := tr₃.append (NetE (DY.Signature.vk ik))
  let tr₅ := tr₄.append (PQStE p { kind := .identity, sk := ik })
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.Network.sendMessage_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  change TraceIkInv tr₅
  have hle₃₅ : tr₃ ≤ tr₅ := Trace.le_trans _ _ _ (Trace.append_le tr₃ _) (Trace.append_le tr₄ _)
  have hle₂₅ : tr₂ ≤ tr₅ := Trace.le_trans _ _ _ (Trace.append_le tr₂ _) hle₃₅
  have hle₀₅ : tr₀ ≤ tr₅ :=
    Trace.le_trans _ _ _ (Trace.append_le tr₀ _) (Trace.le_trans _ _ _ (Trace.append_le tr₁ _) hle₂₅)
  have hnet : Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt (dhPk ik) tr₂.length tr₃ :=
    Trace.at?_append tr₂ (NetE (dhPk ik))
  refine traceIkInv_of_reg_ext hle₀₅ hInv₀ hguard
    (DY.Bytes.AttackerKnows_le _ _ _ hle₃₅ hnet.attackerKnows)
    (fun p' ik' h5 => by
      obtain ⟨vk', hon', j, hev2⟩ := hasRegisteredIk_append_other rfl
        (hasRegisteredIk_append_other rfl (hasRegisteredIk_append_other rfl h5))
      rcases eventLoggedAt_append_same hev2 with ⟨_, hev1⟩ | ⟨_, heq⟩
      · exact .inl (hasRegisteredIk_append_other rfl ⟨vk', hon', j, hev1⟩)
      · injection heq with hp hik _ _; exact .inr ⟨hp.symm, hik.symm⟩)
    (fun p' st j hst hk => (pqxdhStoredAt_append_same hst).elim
      (fun ⟨_, h4⟩ => (hInv₀.pqxIdReg p' st j (pqxdhStoredAt_append_other rfl
        (pqxdhStoredAt_append_other rfl (pqxdhStoredAt_append_other rfl
          (pqxdhStoredAt_append_other rfl h4)))) hk).mono hle₀₅)
      (fun ⟨_, hp_eq, hst_eq⟩ => by
        subst hp_eq hst_eq
        exact ⟨DY.Signature.vk ik, true, tr₁.length, eventLoggedAt_mono hle₂₅ (eventLoggedAt_here tr₁ ev)⟩))
    (NoNewTRStore.trans (NoNewTRStore.append_other rfl)
      (NoNewTRStore.trans (NoNewTRStore.append_other rfl)
        (NoNewTRStore.trans (NoNewTRStore.append_other rfl)
          (NoNewTRStore.trans (NoNewTRStore.append_other rfl) (NoNewTRStore.append_other rfl)))))

private theorem ikInv_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    Preserves TraceIkInv (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx) := by
  intro tr₀ hInv₀; unfold DY.Libsignal.PQXDH.registerCorruptIdentity
  refine bind_guardOnTrace_ik _ tr₀ hInv₀ fun hguard =>
    bind_receiveMessage_at skIdx tr₀ hInv₀ fun sk _ hsk_knows => ?_
  let ev1 := DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p (dhPk sk) (DY.Signature.vk sk) false
  let tr₁ := tr₀.append (PQEvE ev1)
  have hInv₁ : TraceIkInv tr₁ :=
    traceIkInv_of_reg_ext (Trace.append_le tr₀ _) hInv₀ hguard
      (DY.Bytes.AttackerKnows_le _ _ _ (Trace.append_le tr₀ _)
        (DiffieHellman.attacker_knows_dhPk sk tr₀ hsk_knows))
      (fun p' ik' ⟨vk', hon', j, hev1⟩ => (eventLoggedAt_append_same hev1).elim
        (fun ⟨_, hev0⟩ => .inl ⟨vk', hon', j, hev0⟩)
        (fun ⟨_, heq⟩ => by injection heq with hp hik _ _; exact .inr ⟨hp.symm, hik.symm⟩))
      (fun p' st j hst hk => (hInv₀.pqxIdReg p' st j (pqxdhStoredAt_append_other rfl hst) hk).mono
        (Trace.append_le tr₀ _))
      (NoNewTRStore.append_other rfl)
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.mk_eq_1,
    DY.Traceful.run_eq_1]
  exact traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h) hInv₁

private theorem ikInv_bobStart (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regIdxA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves TraceIkInv (DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := by
  intro tr₀ hInv₀
  refine preserves_bobStart_tail_at b a kh regIdxA mh pqIdx spqrMsgIdx hInv₀ (ikO rfl rfl rfl)
    (fun _ _ _ _ _ => ikO rfl rfl rfl)
    (fun _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h))
    fun sB sS sQ o ikA ek ct keys _ msg seed c' spqr' _ pqSalt m tr_pre
      hikB _ ⟨vkA, honA, hregA⟩ _ _ _ _ _ _ hle_pre _ _ hInv_pre => ?_
  dsimp only
  let dhs := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd tr₀.length 32
  let st := bobRatchetedSt a (dhPk sB) ikA keys sS msg.ratchetKey dhs
  let c := bobRatchetedChain keys msg.ratchetKey sS
  let t1 := tr_pre.append (PQEvE (.BobDone b a (dhPk sB) ikA (dhPk sS)
    (PQKem.kemPk sQ) (o.map dhPk) ek ct keys))
  let t2 := t1.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs)))
  let t3 := t2.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
  let t4 := t3.append (CEvE (.HandshakeSession (st.sessionInfo b) tr_pre.length))
  let skipped := msg.counter.toNat - c.index.toNat
  let childIdx := t4.length + skipped + 2
  let skAct := logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
    c.chainKey c.index skipped
  let t5 := (skAct.run t4).2.val
  let t6 := t5.append (TREvE (.Received b st.peer msg.ratchetKey msg.counter m))
  let t7 := t6.append (TREvE (.MessageKey (st.sessionInfo b) .receiver seed pqSalt
    msg.counter c.rIdx childIdx))
  rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
    run_logMessageKeyAndStore_snd]
  have hInv4 : TraceIkInv t4 := ikO rfl rfl rfl (ikO rfl rfl rfl (ikO rfl rfl rfl
    (traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h) hInv_pre)))
  have hInv5 : TraceIkInv t5 := logSkippedKeys_preserves (P := fun _ _ => True)
    (fun _ _ => trivial) (fun _ => trivial) (fun _ => ikO rfl rfl rfl)
    _ _ _ _ _ _ _ _ trivial hInv4
  have hle_fin : tr₀ ≤ t7 := Trace.le_trans _ _ _ hle_pre
    (Trace.le_trans _ _ _ (Trace.append_le tr_pre _)
      (Trace.le_trans _ _ _ (Trace.append_le t1 _)
        (Trace.le_trans _ _ _ (Trace.append_le t2 _)
          (Trace.le_trans _ _ _ (Trace.append_le t3 _)
            (Trace.le_trans _ _ _ (skAct.run t4).2.property
              (Trace.le_trans _ _ _ (Trace.append_le t5 _) (Trace.append_le t6 _)))))))
  exact traceIkInv_append_trSt (tr := t7)
    ⟨⟨dhPk sB, (hInv₀.pqxIdReg b { kind := .identity, sk := sB } kh.ik hikB rfl).mono hle_fin, rfl⟩,
     ⟨ikA, HasRegisteredIk.mono hle_fin ⟨vkA, honA, regIdxA, hregA⟩, rfl⟩⟩
    (ikO rfl rfl rfl (ikO rfl rfl rfl hInv5))

private theorem traceIkInv_reachable {tr : ExecTrace} (hreach : tr.Reachable reachability) :
    TraceIkInv tr := by
  have hSk : ∀ s pk rIdx src k ck n t, TraceIkInv t →
      TraceIkInv ((logSkippedKeys s pk rIdx src ck n k).run t).2.val :=
    fun s pk rIdx src k ck n t h => logSkippedKeys_preserves (P := fun _ _ => True)
      (fun _ _ => trivial) (fun _ => trivial) (fun _ => ikO rfl rfl rfl) s pk rIdx src k ck n t trivial h
  refine composed_reachable_induction traceIkInv_nil (fun _ _ _ h => ikO rfl rfl rfl h)
    ikInv_registerIdentity ikInv_registerCorruptIdentity
    (preserves_genSignedPrekey (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h))
      (fun _ _ _ => traceIkInv_append_pqSt_nonId (by nofun)))
    (preserves_genPQPrekey (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h))
      (fun _ _ _ => traceIkInv_append_pqSt_nonId (by nofun)))
    (preserves_genOneTimePrekey (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h))
      (fun _ _ _ => traceIkInv_append_pqSt_nonId (by nofun)))
    (fun a b idH regB bh t hInv =>
      preserves_aliceStart_at a b idH regB bh hInv (ikO rfl rfl rfl hInv)
        fun ikA ikB vkB _ _ _ hon hstA hregB _ _ _ hle08 _ =>
          traceIkInv_append_trSt
            ⟨⟨dhPk ikA, (hInv.pqxIdReg a { kind := .identity, sk := ikA } idH hstA rfl).mono hle08, rfl⟩,
             ⟨ikB, HasRegisteredIk.mono hle08 ⟨vkB, hon, regB, hregB⟩, rfl⟩⟩
            (ikO rfl rfl rfl (ikO rfl rfl rfl
              (traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)
                (ikO rfl rfl rfl (ikO rfl rfl rfl (ikO rfl rfl rfl (ikO rfl rfl rfl (ikO rfl rfl rfl hInv)))))))))
    ikInv_bobStart
    (fun me stH coinsLen pqIdx t hInv =>
      preserves_messageEncrypt_at me stH coinsLen pqIdx hInv (fun _ _ => ikO rfl rfl rfl)
        (fun _ _ _ => ikO rfl rfl rfl) (fun _ _ _ => ikO rfl rfl rfl)
        fun st _ hst _ hle03 hle35 hInv5 =>
          let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := hInv.trStOK me st stH hst
          let hle05 := Trace.le_trans _ _ _ hle03 hle35
          ikO rfl rfl rfl (traceIkInv_append_trSt ⟨⟨ikM, hM.mono hle05, hm⟩, ⟨ikP, hP.mono hle05, hp⟩⟩ hInv5))
    (preserves_messageEncryptAbort (fun _ _ => ikO rfl rfl rfl))
    (fun me stH msgH pqIdx spqrIdx t hInv =>
      preserves_messageDecrypt_at me stH msgH pqIdx spqrIdx hInv (ikO rfl rfl rfl)
        (fun _ _ _ _ _ _ => ikO rfl rfl rfl) (fun _ _ _ => ikO rfl rfl rfl)
        fun st0 st _ _ _ _ _ _ _ _ _ _ _ hst0 _ _ hspec _ _ _ hle _ _ hle_t7 _ hInv_t =>
          ⟨hSk _ _ _ _ _ _ _ _ hInv_t, fun hInv7 => by
            obtain ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := hInv.trStOK me st0 stH hst0
            have hle07 := Trace.le_trans _ _ _ hle hle_t7
            rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
              exact traceIkInv_append_trSt ⟨⟨ikM, hM.mono hle07, hm⟩, ⟨ikP, hP.mono hle07, hp⟩⟩ hInv7⟩)
    (fun me stH msgH evH pqIdx spqrIdx t hInv =>
      preserves_messageDecryptSkipped_at me stH msgH evH pqIdx spqrIdx hInv
        (fun _ _ _ _ _ => ikO rfl rfl rfl) (fun _ _ _ => ikO rfl rfl rfl)
        fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hInv4 =>
          let ⟨⟨ikM, hM, hm⟩, ⟨ikP, hP, hp⟩⟩ := hInv.trStOK me st stH hst
          traceIkInv_append_trSt ⟨⟨ikM, hM.mono hle04, hm⟩, ⟨ikP, hP.mono hle04, hp⟩⟩ hInv4)
    (preserves_exposeKey (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl))
    (preserves_exposeSpqr (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl))
    (preserves_exposeSkipped (fun _ _ => ikO rfl rfl rfl) (fun _ _ => ikO rfl rfl rfl))
    (preserves_compromiseIK (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_compromiseSPK (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_compromisePQSPK (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_compromiseOPK (fun _ _ => ikO rfl rfl rfl)
      (fun _ _ _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_breakDH (fun _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_breakKEM (fun _ => traceIkInv_append_pqEv_nonReg (by rintro _ _ _ _ h; nomatch h)))
    (preserves_invertDH (fun _ _ => ikO rfl rfl rfl))
    (preserves_invertKEM (fun _ _ => ikO rfl rfl rfl))
    hreach

theorem trState_ik_of_reachable {tr : ExecTrace} {p : Participant} {st : TRState} {i : Nat}
    (hreach : tr.Reachable reachability)
    (hst : Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st i tr) :
    st.peerIk.AttackerKnows tr ∧ st.myIk.AttackerKnows tr ∧
    (∃ ikMe vk honest j,
      tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered p ikMe vk honest) j ∧
      st.myIk = serializedIk ikMe) ∧
    (∃ ikPeer vk honest j,
      tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered st.peer ikPeer vk honest) j ∧
      st.peerIk = serializedIk ikPeer) := by
  have hInv := traceIkInv_reachable hreach
  obtain ⟨⟨ikMe, ⟨vkM, honM, jM, hMe⟩, hmy⟩, ⟨ikPeer, ⟨vkP, honP, jP, hPeer⟩, hpeer⟩⟩ :=
    hInv.trStOK p st i hst
  exact ⟨hpeer ▸ serializedIk_attackerKnows (hInv.regKnows st.peer ikPeer ⟨vkP, honP, jP, hPeer⟩),
    hmy ▸ serializedIk_attackerKnows (hInv.regKnows p ikMe ⟨vkM, honM, jM, hMe⟩),
    ⟨ikMe, vkM, honM, jM, hMe, hmy⟩, ⟨ikPeer, vkP, honP, jP, hPeer, hpeer⟩⟩

theorem ikShapeTR_of_trStateStoredAt {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {st : TRState} {i : Nat}
    (hRun : ModelRun r₀ ms)
    (hst : Symbolic.Swarm.CREF.TR.G1.TRStateStoredAt p st i (runTraceMoves r₀ ms)) :
    IkShapeTR r₀ (runTraceMoves r₀ ms) p st := by
  have hInv := traceIkInv_reachable hRun.2.2.1.1
  obtain ⟨⟨ikMe, hMe, hmy⟩, ⟨ikPeer, hPeer, hpeer⟩⟩ := hInv.trStOK p st i hst
  exact ⟨hpeer ▸ serializedIk_attackerKnows (hInv.regKnows st.peer ikPeer hPeer),
    hmy ▸ serializedIk_attackerKnows (hInv.regKnows p ikMe hMe),
    hInv.regUniq, ⟨ikMe, hMe, hmy⟩, ⟨ikPeer, hPeer, hpeer⟩⟩
end IkShapeTRProof

end Symbolic.Swarm.CREF.TR.RecvDecStep
