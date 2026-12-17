/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA -- proof-setup: allow-public-import
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Cross-Seed MAC Collision Predicate and Exclusion Hypothesis

Defines `skippedSeedsFor`, `A2bCrossSeedMacGuess`, and `A2bCrossSeedExcl`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep

section
open Symbolic.Swarm.CREF.TR
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)

cref_open
open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E CryptoVerification.E2E.Record
open CryptoVerification.SessionModel.AdvanceAndFrame
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.RngG Proofs.libsignal.RngG.CliPure.R3
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec)

abbrev SpqrSem := OpaqueSymbolSemantics
abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent

abbrev keyToBytes32_bytesToKey32_tr := @SendRetCoinsCliPure.keyToBytes32_bytesToKey32_c
abbrev length_hmacWith_tr := @CryptoVerification.LibsignalSpqrV1.length_hmacWith
abbrev run_bind_fst := @RecvDec.run_bind_fst
abbrev run_bind_snd := @RecvDec.run_bind_snd
abbrev getLocalState_fst := @RecvDec.getLocalState_fst
abbrev at?_append_of_lt := @RecvDec.at?_append_of_lt
abbrev at?_eq_none_of_le := @RecvDec.at?_eq_none_of_le
abbrev trace_snoc_at_length := @RecvDec.trace_snoc_at_length
abbrev trace_append_at_length := @RecvDec.trace_append_at_length
abbrev at?_append_non_entry := @RecvDec.at?_append_non_entry
abbrev isCurrentSnapshot_append_non_st := @RecvDec.isCurrentSnapshot_append_non_st
abbrev vec32_toList_of_length_eq_tr := @vec32_toList_of_length_eq

@[expose] def logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat) :
    DY.Bytes → UInt32 → Nat → ExecTrace → ExecTrace
  | _, _, 0, tr => tr
  | ck, n, k + 1, tr =>
    logSkippedKeysTr s pk rIdx sourceStateIdx (kdfCk ck).1 (n + 1) k
      (tr.append (⟨TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx sourceStateIdx⟩ : TREntry))

theorem logSkippedKeysTr_length (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    (logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).length = tr.length + k := by
  induction k generalizing ck n tr with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih =>
    unfold logSkippedKeysTr
    rw [ih, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    omega

theorem logSkippedKeysTr_le (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    tr ≤ logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr := by
  induction k generalizing ck n tr with
  | zero => exact Trace.le_refl tr
  | succ k ih =>
    exact Trace.le_trans _ _ _ (Trace.append_le tr _) (ih (kdfCk ck).1 (n + 1) _)

theorem at?_stEntry_logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) (i : Nat) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option StEntry) =
      (tr.at? i : Option StEntry) := by
  induction k generalizing ck n tr with
  | zero => rfl
  | succ k ih => exact (ih ..).trans (at?_append_non_entry _ _ rfl i)

theorem at?_trEntry_logSkippedKeysTr_lt (s : SessionInfo) (pk : DY.Bytes)
    (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace)
    {i : Nat} (hi : i < tr.length) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option TREntry) =
      (tr.at? i : Option TREntry) := by
  have hle := logSkippedKeysTr_le s pk rIdx sourceStateIdx ck n k tr
  have hi' := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le _ _ i hi hle]

theorem at?_trEntry_logSkippedKeysTr_add (s : SessionInfo) (pk : DY.Bytes)
    (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace)
    {j : Nat} (hj : j < k) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? (tr.length + j) : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s pk (n + UInt32.ofNat j)
        (kdfCk (chainKeyAt ck j)).2 rIdx sourceStateIdx⟩ := by
  induction k generalizing ck n tr j with
  | zero => omega
  | succ k ih =>
    unfold logSkippedKeysTr
    cases j with
    | zero =>
      rw [Nat.add_zero, at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _
        (by rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega), Trace.at?_append]
      have hn : n + UInt32.ofNat 0 = n := UInt32.add_zero n
      rw [hn]
      rfl
    | succ j' =>
      have hlen : tr.length + (j' + 1) =
          (tr.append (⟨TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx sourceStateIdx⟩ :
            TREntry)).length + j' := by
        rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        omega
      rw [hlen, ih (kdfCk ck).1 (n + 1) _ (by omega)]
      have hn : (n + 1) + UInt32.ofNat j' = n + UInt32.ofNat (j' + 1) :=
        UInt32.eq_of_toBitVec_eq (by
          change n.toBitVec + 1#32 + BitVec.ofNat 32 j' = n.toBitVec + BitVec.ofNat 32 (j' + 1)
          rw [BitVec.ofNat_add]
          ac_rfl)
      rw [hn]
      rfl

@[expose] def decTailTr (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) : ExecTrace :=
  let tr_sk := logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre
  let tr_rcv := tr_sk.append (⟨TREvent.Received me st1.peer pk n ptTerm⟩ : TREntry)
  (tr_rcv.append (⟨TREvent.MessageKey (st1.sessionInfo me) .receiver
    seed pqSalt n c.rIdx stateIdx⟩ : TREntry)).append
    (⟨⟨me, { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }⟩⟩ : StEntry)

theorem decTailTr_length (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    (decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).length =
      tr_pre.length + (n.toNat - c.index.toNat) + 3 := by
  unfold decTailTr
  have hlen := logSkippedKeysTr_length (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey
    c.index (n.toNat - c.index.toNat) tr_pre
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  omega

theorem at?_trEntry_decTailTr_lt (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) {i : Nat} (hi : i < tr_pre.length) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at? i : Option TREntry) =
      (tr_pre.at? i : Option TREntry) := by
  unfold decTailTr
  have hlen := logSkippedKeysTr_length (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey
    c.index (n.toNat - c.index.toNat) tr_pre
  rw [at?_append_non_entry _ _ rfl,
    at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
    at?_append_of_lt _ _ (by omega), at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi]

theorem mem_setRecvChain_tr {chains : List RecvChain} {chain c : RecvChain}
    (hc : c ∈ setRecvChain chains chain) : c = chain ∨ c ∈ chains := by
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  split
  · exact Or.inl rfl
  · exact Or.inr hc0

theorem findRecvChain_eq_some_of_getElem?_nodup_tr (chains : List RecvChain) (ci : Nat)
    (c : RecvChain) (hNodup : (chains.map RecvChain.ratchetKey).Nodup)
    (hGet : chains[ci]? = some c) : findRecvChain chains c.ratchetKey = some c := by
  induction chains generalizing ci with
  | nil => simp at hGet
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hNotMem, hNodupTl⟩
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      simp [findRecvChain, List.find?]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hGet
      have hNe : (hd.ratchetKey == c.ratchetKey) = false :=
        beq_false_of_ne fun h => hNotMem (h ▸ List.mem_map_of_mem (List.mem_of_getElem? hGet))
      unfold findRecvChain at ih ⊢
      simp [List.find?, hNe, ih k hNodupTl hGet]

theorem map_ite_ratchetKey_eq_self_tr {ys : List RecvChain} {c' : RecvChain}
    (hNo : ∀ y ∈ ys, y.ratchetKey ≠ c'.ratchetKey) :
    (ys.map fun c0 => if (c0.ratchetKey == c'.ratchetKey) = true then c' else c0) = ys :=
  (List.map_congr_left (g := id) fun y hy => by simp [beq_false_of_ne (hNo y hy)]).trans
    (List.map_id ys)

theorem setRecvChain_eq_set_of_getElem?_nodup_tr (chains : List RecvChain) (ci : Nat)
    (c c' : RecvChain) (hNodup : (chains.map RecvChain.ratchetKey).Nodup)
    (hGet : chains[ci]? = some c) (hKey : c'.ratchetKey = c.ratchetKey) :
    setRecvChain chains c' = chains.set ci c' := by
  induction chains generalizing ci with
  | nil => simp at hGet
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hNotMem, hNodupTl⟩
    cases ci with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      unfold setRecvChain
      simp only [List.map_cons, beq_iff_eq.mpr hKey.symm, ↓reduceIte, List.set_cons_zero]
      exact congrArg (c' :: ·)
        (map_ite_ratchetKey_eq_self_tr fun y hy h => hNotMem (hKey ▸ h ▸ List.mem_map_of_mem hy))
    | succ k =>
      simp only [List.getElem?_cons_succ] at hGet
      have hNe : (hd.ratchetKey == c'.ratchetKey) = false :=
        beq_false_of_ne fun h =>
          hNotMem (h ▸ hKey ▸ List.mem_map_of_mem (List.mem_of_getElem? hGet))
      unfold setRecvChain at ih ⊢
      simp only [List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte, List.set_cons_succ]
      exact congrArg (hd :: ·) (ih k hNodupTl hGet)

theorem consumeMessageKey_eq_some_iff_tr (c : RecvChain) (counter : UInt32) (seed : DY.Bytes)
    (c' : RecvChain) :
    consumeMessageKey c counter = some (seed, c') ↔
      ¬ counter < c.index ∧ counter.toNat - c.index.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps ∧
      counter ≠ u32Max ∧
      seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 ∧
      c' = { c with
        chainKey := (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1
        index := counter + 1 } := by
  unfold consumeMessageKey
  constructor
  · intro h
    split at h; · cases h
    next h1 =>
      split at h; · cases h
      next h2 =>
        split at h; · cases h
        next h3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h1, Nat.le_of_not_gt h2, h3, h.1.symm, h.2.symm⟩
  · rintro ⟨h1, h2, h3, rfl, rfl⟩
    simp [h1, Nat.not_lt.mpr h2, h3]

theorem stateRel_sessionToRecordRec_iff_tr (interpretation : ExternInterpretation)
    (S : SpqrSem) (g : Ghost) (st : TRState)
    (s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))) :
    StateRel interpretation S g st (sessionToRecordRec s) ↔
      eraseSkipped (eraseUnmodelled (sessionToSessionRec s)) =
        sessionOf interpretation (gamma interpretation S g) st := by
  simp [StateRel, sessionToRecordRec]

@[expose] def modelRecvChainOfTr (interpretation : ExternInterpretation) (S : SpqrSem)
    (g : Ghost) (c : RecvChain) : ReceiverChain :=
  { senderRatchetKey := ⟨vec32 (gamma interpretation S g c.ratchetKey)⟩
    chainKey := some ⟨bytesToKey32 (gamma interpretation S g c.chainKey), c.index.toBitVec⟩
    messageKeys := [] }

@[simp] theorem eraseRecvChain_modelRecvChainOfTr (interpretation : ExternInterpretation)
    (S : SpqrSem) (g : Ghost) (c : RecvChain) :
    eraseRecvChain (modelRecvChainOfTr interpretation S g c) =
      modelRecvChainOfTr interpretation S g c := rfl

end

section

cref_open
open DY.Libsignal.TripleRatchet
  (SessionInfo TRState TRSignalMsg TREvent parseTrSignalMsg findRecvChain
   consumeMessageKey computeMac messageVersion trMsgKeys)
open CryptoProofLib.Refinement (ExternInterpretation)

/-- Cached `SkippedKeyStored` seeds on `tr` matching `msg.ratchetKey` and `msg.counter`. -/
@[expose] def skippedSeedsFor (tr : ExecTrace) (msg : TRSignalMsg) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt TREvent i with
    | some (.SkippedKeyStored _ pk n seed _ _) =>
      if pk = msg.ratchetKey ∧ n = msg.counter then some seed else none
    | _ => none

/-- Predicate asserting that `t` carries a valid MAC under a cached skipped seed `seed`
whose concretized bytes also match a MAC from a distinct receive-chain seed `seed'`. -/
@[expose] def A2bCrossSeedMacGuess (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (t : DY.Bytes) : Prop :=
  let tr := runTraceMoves r ms
  ∃ msg, parseTrSignalMsg t = some msg ∧ msg.version = messageVersion ∧
    ∃ seed ∈ skippedSeedsFor tr msg, ∃ (salt : DY.Bytes) (st₀ : TRState),
      st₀ ∈ availableStates r tr ∧
      (findRecvChain st₀.toDRState.recv msg.ratchetKey).isSome = true ∧
      msg.mac = computeMac (trMsgKeys salt seed).macKey st₀.peerIk st₀.myIk msg.wire ∧
    ∃ st ∈ availableStates r tr, ∃ c ∈ st.toDRState.recv, ∃ seed' c',
      gamma interpretation S g c.ratchetKey = gamma interpretation S g msg.ratchetKey ∧
      consumeMessageKey c msg.counter = some (seed', c') ∧
      gamma interpretation S g seed' ≠ gamma interpretation S g seed ∧
    ∃ k ∈ ownKeys r tr st msg,
      gamma interpretation S g
        (computeMac (trMsgKeys k seed').macKey st.peerIk st.myIk msg.wire) =
        gamma interpretation S g msg.mac

/-- Exclusion hypothesis reducing `A2bCrossSeedMacGuess` to `RecvCollision`. -/
@[expose] def A2bCrossSeedExcl (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (_acc : List MachineEvent) : Prop :=
  ∀ t, A2bCrossSeedMacGuess interpretation r₀ S g ms t →
    RecvCollision interpretation r₀ S g ms t

theorem a2b_mem_skippedSeedsFor {tr : ExecTrace} {skIdx : Nat} {s : SessionInfo}
    {msg : TRSignalMsg} {seed : DY.Bytes} {rIdx srcIdx : Nat}
    (hsk : (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
      some ⟨TREvent.SkippedKeyStored s msg.ratchetKey msg.counter seed rIdx srcIdx⟩) :
    seed ∈ skippedSeedsFor tr msg := by
  have hlt : skIdx < tr.length := by
    by_contra h
    simp only [DY.Trace.at?, h, ↓reduceDIte] at hsk
    cases hsk
  refine List.mem_filterMap.mpr ⟨skIdx, List.mem_range.mpr hlt, ?_⟩
  simp [DY.Trace.getEventAt_eq_1, hsk]

end

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
