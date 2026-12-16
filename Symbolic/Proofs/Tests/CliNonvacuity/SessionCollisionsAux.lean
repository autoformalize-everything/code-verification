/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Symbolic Trace, Vis, and Salt Reduction Lemmas

Reduces `ExecTrace`, `VisEntry`, `ProtocolSetup`, and `honestSaltsOf` queries at call cuts
`k ∈ {3, 4, 6, 10}` (`storedStates`, `storedSecrets`, `send`-entry terms, `plaintextTerms`,
`saltsAt`, `whisperTrials`, `storedRatchetKeys`, `bobDoneBaseKeys`, and `setupPublic`/`setupSecret`)
to explicit constructor lists of `DY.Bytes` and `TRState` terms so `decide +kernel` collision
checks do not traverse monadic `Traceful` definitions.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux

open DY.Libsignal.Composed.Refinement (VisEventKind aliceDraws lastSent newIndices newRandoms randTerm
  receivedPlaintext rngEntry setupTrace kyberCoinEntries exposures pqExposureAt trExposureAt
  Step aliceVis bobVis decVis encDraws)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState anyEventOnTrace)
open DY.Libsignal.TripleRatchet (anyEventOnTrace_eq_at?)

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg TREvent messageVersion recvChainFor consumeMessageKey skippedSeeds)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry setupPublic setupSecret setupSent setupRandoms
   storedStates availableStates ownKeys storedSecrets plaintextTerms
   TrialCtx whisperTrials storedRatchetKeys bobDoneBaseKeys gamma)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (registerIdentityTr genSignedPrekeyTr genPQPrekeyTr Runs.registerIdentity Runs.genSignedPrekey Runs.genPQPrekey
   NetE StP rnd encMsg encSt encTr aliceTr aliceTrOpt exposeCkrTr exposeCksTr)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB spkNonce pqNonce o1 m0 m1 m2 m3 key0 key1 key2 key3 stA0 stA1 stA2 stA4 stA5 stB1 stB2 stB3
   t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
   t4_length t5_length t6_length t7_length t8_length t9_length t10_length t13_length)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (decEqBytesFast instDecidableEqBytes_eq_fast instDecidableEqBytes_pq instDecidableEqBytes_composed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (r0Comp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (move0_init move1_enc0 move2_enc1 move3_bobStart move4_dec1 move5_encReply0
   move6_decReply0 move7_leakCkr move8_leakCks move9_enc2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
  (trAt visAt saltsAt saltStep saltSteps visBetween encSendBetween visSteps)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
  (ekTerm ctTerm msg0Term msg1Term msgReply0Term msg2Term x4Rep setupTrace_r0Comp)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_append_of_lt)

/-! ## Fast `@decide` Rewrites for Symbolic `DY.Bytes` Equality -/

theorem decide_bytes_composed_eq_fast (a b : DY.Bytes) :
    @decide (a = b) (@DY.instDecidableEqBytes DY.Libsignal.Composed.instBytesFunctor_symbolic a b) =
    @decide (a = b) (decEqBytesFast a b) := by rw [instDecidableEqBytes_composed]

theorem decide_bytes_tr_eq_fast (a b : DY.Bytes) : @decide (a = b) (@DY.instDecidableEqBytes
        (@DY.Libsignal.TripleRatchet.HasExecBytes.bytesFunc
          (@DY.Libsignal.Composed.HasExecBytes.toTRExecBytes DY.Libsignal.Composed.instHasExecBytes)) a b) =
    @decide (a = b) (decEqBytesFast a b) := by rw [instDecidableEqBytes_eq_fast]

theorem decide_bytes_pq_eq_fast (a b : DY.Bytes) :
    @decide (a = b) (@DY.instDecidableEqBytes DY.Libsignal.PQXDH.HasExecBytes.bytesFunc a b) =
    @decide (a = b) (decEqBytesFast a b) := by rw [instDecidableEqBytes_pq]

/-! ## Pure Constructor Form of `t1..t4` and `r0Comp` Setup Lookups -/

private abbrev projInj {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2] (e : E1) : Option E2 :=
  TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry)

private theorem length_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem at?_append_self {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) :
    ((tr.append e).at? tr.length : Option E2) = projInj e := by
  rw [DY.Trace.append_eq_1]
  have hlt : tr.length < (tr.snoc (TraceEntryHas.inj e)).length := by rw [DY.Trace.length_eq_2]; omega
  simp only [Trace.at?, hlt, DY.Trace.at_eq_2, ↓reduceDIte]

private theorem getMessageSentAt_append_of_lt {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    (tr.append e).getMessageSentAt i = tr.getMessageSentAt i := by
  simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt tr e hi]

private theorem getMessageSentAt_append_self (tr : ExecTrace) (b : DY.Bytes) :
    (tr.append (NetE b)).getMessageSentAt tr.length = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_self]; rfl

private theorem range_filterMap_at?_append {E1 E2 α : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) (f : Option E2 → Option α) :
    ((List.range (tr.append e).length).filterMap fun i => f ((tr.append e).at? i)) =
      ((List.range tr.length).filterMap fun i => f (tr.at? i)) ++ (f (projInj e)).toList := by
  rw [length_append, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, at?_append_self]
  exact congrArg (· ++ _) (List.filterMap_congr fun i hi => by rw [at?_append_of_lt tr e (List.mem_range.mp hi)])

private theorem newIndices_filterMap_at?_append {E1 E2 α : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr₀ tr : ExecTrace) (e : E1) (f : Nat → Option E2 → Option α) (hle : tr₀.length ≤ tr.length) :
    ((newIndices tr₀ (tr.append e)).filterMap fun i => f i ((tr.append e).at? i)) =
      ((newIndices tr₀ tr).filterMap fun i => f i (tr.at? i)) ++ (f tr.length (projInj e)).toList := by
  unfold newIndices
  rw [length_append, show tr.length + 1 - tr₀.length = (tr.length - tr₀.length) + 1 by omega,
    List.range'_concat, show tr₀.length + 1 * (tr.length - tr₀.length) = tr.length by omega,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, at?_append_self]
  refine congrArg (· ++ _) (List.filterMap_congr fun i hi => ?_)
  have := List.mem_range'_1.mp hi; rw [at?_append_of_lt tr e (by omega)]

private theorem someEventB_nil (p : PQXDHEvent → Bool) : (anyEventOnTrace PQXDHEvent) Trace.nil p = false := by
  rw [anyEventOnTrace_eq_at?, DY.Trace.length_eq_1]; rfl

private theorem someEventB_append {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) (p : PQXDHEvent → Bool) :
    (anyEventOnTrace PQXDHEvent) (tr.append e) p = ((anyEventOnTrace PQXDHEvent) tr p ||
        match (projInj e : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) with | some x => p x.ev | none => false) := by
  rw [anyEventOnTrace_eq_at?, anyEventOnTrace_eq_at?, length_append, List.range_succ,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false, at?_append_self]
  refine congrArg₂ Bool.or ?_ (by cases (projInj e : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) <;> rfl)
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun i => and_congr_right fun hi => by rw [at?_append_of_lt tr e (List.mem_range.mp hi)]

private theorem newIndices_nil_getMessageSentAt_append {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) :
    ((newIndices Trace.nil (tr.append e)).filterMap fun i => (tr.append e).getMessageSentAt i) =
      ((newIndices Trace.nil tr).filterMap fun i => tr.getMessageSentAt i) ++
      ((projInj e : Option Network.ExecEntryT).map (·.msg)).toList := by
  have hget : ∀ (tr' : ExecTrace) i, tr'.getMessageSentAt i = (tr'.at? i : Option Network.ExecEntryT).map (·.msg) :=
    fun tr' i => by rw [DY.Trace.getMessageSentAt_eq_1]; cases (tr'.at? i : Option Network.ExecEntryT) <;> rfl
  simp only [hget]
  exact newIndices_filterMap_at?_append (E2 := Network.ExecEntryT) Trace.nil tr e
    (fun _ o => o.map (·.msg)) (by rw [DY.Trace.length_eq_1]; exact Nat.zero_le _)

private theorem newRandoms_append {E1 : Type} [ExecTraceTypes.Has E1]
    (tr₀ tr : ExecTrace) (e : E1) (hle : tr₀.length ≤ tr.length) :
    newRandoms tr₀ (tr.append e) = newRandoms tr₀ tr ++
      ((projInj e : Option Random.ExecEntryT).map fun r => (randTerm tr.length r.length, r.length)).toList := by
  unfold newRandoms
  exact newIndices_filterMap_at?_append (E2 := Random.ExecEntryT) tr₀ tr e
    (fun i (o : Option Random.ExecEntryT) => o.map fun r => (randTerm i r.length, r.length)) hle

private theorem newRandoms_nil_append {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) :
    newRandoms Trace.nil (tr.append e) = newRandoms Trace.nil tr ++
      ((projInj e : Option Random.ExecEntryT).map fun r => (randTerm tr.length r.length, r.length)).toList :=
  newRandoms_append Trace.nil tr e (by rw [DY.Trace.length_eq_1]; exact Nat.zero_le _)

@[expose] def t1Pure : ExecTrace := registerIdentityTr Trace.nil "alice"
@[expose] def t2Pure : ExecTrace := registerIdentityTr t1Pure "bob"
@[expose] def t3Pure : ExecTrace := genSignedPrekeyTr t2Pure "bob" ikB
@[expose] def t4Pure : ExecTrace := genPQPrekeyTr t3Pure "bob" ikB

theorem t1_eq_pure : t1 = t1Pure :=
  (Runs.registerIdentity (tr := Trace.nil) (p := "alice")
    (by simp only [DY.Libsignal.PQXDH.isRegisteredB, someEventB_nil]; rfl)).2

theorem t2_eq_pure : t2 = t2Pure := by
  unfold t2; rw [t1_eq_pure]
  exact (Runs.registerIdentity (tr := t1Pure) (p := "bob")
    (by simp only [t1Pure, registerIdentityTr, DY.Libsignal.PQXDH.isRegisteredB, someEventB_append, someEventB_nil]; rfl)).2

private theorem t2Pure_at?_9 : t2Pure.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) := by
  have ht1 : t1Pure.length = 5 := by simp only [t1Pure, registerIdentityTr, length_append, DY.Trace.length_eq_1]
  unfold t2Pure registerIdentityTr; dsimp only; rw [ht1]
  convert Trace.at?_append _ _ using 2; simp only [length_append, ht1]

theorem t3_eq_pure : t3 = t3Pure := by
  unfold t3; rw [t2_eq_pure]
  exact (Runs.genSignedPrekey (tr := t2Pure) (b := "bob") (idH := 9) (ik := ikB) t2Pure_at?_9).2

theorem t4_eq_pure : t4 = t4Pure := by
  unfold t4; rw [t3_eq_pure]
  have ht2 : t2Pure.length = 10 := by
    simp only [t2Pure, t1Pure, registerIdentityTr, length_append, DY.Trace.length_eq_1]
  have h9 : t3Pure.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) := by
    unfold t3Pure genSignedPrekeyTr; dsimp only
    repeat rw [at?_append_of_lt _ _ (by simp only [length_append, ht2]; omega)]
    exact t2Pure_at?_9
  exact (Runs.genPQPrekey (tr := t3Pure) (b := "bob") (idH := 9) (ik := ikB) h9).2

theorem setupSent_r0Comp_eq : setupSent r0Comp = [DY.DiffieHellman.dhPk ikA, DY.Signature.vk ikA,
       DY.DiffieHellman.dhPk ikB, DY.Signature.vk ikB, DY.DiffieHellman.dhPk spkB,
       DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spkB)),
       DY.PQKem.kemPk pqskB,
       DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqskB))] := by
  rw [setupSent, setupTrace_r0Comp, t4_eq_pure]
  have hnil : newIndices Trace.nil Trace.nil = [] := by simp [newIndices]
  simp only [t4Pure, t3Pure, t2Pure, t1Pure, registerIdentityTr, genSignedPrekeyTr, genPQPrekeyTr,
    newIndices_nil_getMessageSentAt_append, hnil, List.filterMap_nil, length_append, DY.Trace.length_eq_1]; rfl

private theorem setupRandoms_r0Comp_eq : setupRandoms r0Comp =
      [ikA, ikB, spkB, spkNonce, pqskB, pqNonce] := by
  rw [setupRandoms, setupTrace_r0Comp, t4_eq_pure]
  have hnil : newRandoms Trace.nil Trace.nil = [] := by simp [newRandoms, newIndices]
  simp only [t4Pure, t3Pure, t2Pure, t1Pure, registerIdentityTr, genSignedPrekeyTr, genPQPrekeyTr,
    newRandoms_nil_append, hnil, length_append, DY.Trace.length_eq_1]; rfl

theorem setupPublic_r0Comp_0 : setupPublic r0Comp 0 = DY.DiffieHellman.dhPk ikA := by
  rw [setupPublic, setupSent_r0Comp_eq]; rfl
theorem setupPublic_r0Comp_2 : setupPublic r0Comp 2 = DY.DiffieHellman.dhPk ikB := by
  rw [setupPublic, setupSent_r0Comp_eq]; rfl
theorem setupSecret_r0Comp_1 : setupSecret r0Comp 1 = ikB := by rw [setupSecret, setupRandoms_r0Comp_eq]; rfl
theorem setupSecret_r0Comp_2 : setupSecret r0Comp 2 = spkB := by rw [setupSecret, setupRandoms_r0Comp_eq]; rfl
theorem setupSecret_r0Comp_4 : setupSecret r0Comp 4 = pqskB := by rw [setupSecret, setupRandoms_r0Comp_eq]; rfl

/-! ## `saltsAt`, `visAt` Send/Plaintext Projections, `storedStates`, and `storedSecrets` -/

private theorem length_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes) :
    (encTr tr me stH st pq).length = tr.length + 7 := by simp only [encTr, length_append]

private theorem getMessageSentAt_encTr_of_lt (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (pq : DY.Bytes) {i : Nat} (hi : i < tr.length) :
    (encTr tr me stH st pq).getMessageSentAt i = tr.getMessageSentAt i := by
  unfold encTr; dsimp only
  repeat rw [getMessageSentAt_append_of_lt _ _ (by simp -failIfUnchanged only [length_append]; omega)]

private theorem getMessageSentAt_encTr_pq (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (pq : DY.Bytes) :
    (encTr tr me stH st pq).getMessageSentAt (tr.length + 2) =
      some (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1 := by
  unfold encTr; dsimp only
  iterate 4 rw [getMessageSentAt_append_of_lt _ _ (by simp only [length_append]; omega)]
  convert getMessageSentAt_append_self _ _ using 2; simp only [length_append]

private theorem getMessageSentAt_encTr_last (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (pq : DY.Bytes) :
    (encTr tr me stH st pq).getMessageSentAt (tr.length + 6) =
      some (encMsg st (rnd (tr.length + 1) 32) pq (rnd tr.length 32)) := by
  unfold encTr; dsimp only; convert getMessageSentAt_append_self _ _ using 2; simp only [length_append]

private theorem lastSent_encTr_getD (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes)
    {k : Nat} (hk : tr.length + 6 = k) :
    lastSent tr (encTr tr me stH st pq) = some (((encTr tr me stH st pq).getMessageSentAt k).getD (randTerm 0 0)) := by
  subst hk
  have hm := getMessageSentAt_encTr_last tr me stH st pq
  unfold lastSent; rw [length_encTr]
  simp only [show tr.length < tr.length + 7 by omega, ↓reduceIte,
    show tr.length + 7 - 1 = tr.length + 6 by omega, hm]; rfl

private theorem newRandoms_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes) :
    newRandoms tr (encTr tr me stH st pq) = [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32)] := by
  unfold encTr; dsimp only
  repeat rw [newRandoms_append _ _ _ (by simp -failIfUnchanged only [length_append]; omega)]
  simp only [newRandoms, newIndices, Nat.sub_self, List.range'_zero, List.filterMap_nil, length_append]; rfl

private theorem saltStep_encTr (me' : Participant) (stH' len pqIdx : Nat)
    (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes) (hne : pqIdx ≠ tr.length + 3) :
    saltStep (.messageEncrypt me' stH' len pqIdx) tr (encTr tr me stH st pq) =
      [(DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1] := by
  simp only [saltStep, hne, ↓reduceIte, getMessageSentAt_encTr_pq]; rfl

private theorem saltSteps_prefix : saltSteps.take 10 = [[], [key0], [key1], [], [], [key2], [], [], [], [key3]] := by
  dsimp only [saltSteps, List.take, move0_init, move1_enc0, move2_enc1, move3_bobStart,
    move4_dec1, move5_encReply0, move6_decReply0, move7_leakCkr, move8_leakCks, move9_enc2]
  have s1 : saltStep (.messageEncrypt "alice" 30 32 33) t5 t6 = [key0] := by
    unfold t6; rw [saltStep_encTr _ _ _ _ _ _ _ _ _ (by rw [t5_length]; omega), t5_length]; rfl
  have s2 : saltStep (.messageEncrypt "alice" 36 32 40) t6 t7 = [key1] := by
    unfold t7; rw [saltStep_encTr _ _ _ _ _ _ _ _ _ (by rw [t6_length]; omega), t6_length]; rfl
  have s5 : saltStep (.messageEncrypt "bob" 57 32 60) t9 t10 = [key2] := by
    unfold t10; rw [saltStep_encTr _ _ _ _ _ _ _ _ _ (by rw [t9_length]; omega), t9_length]; rfl
  have s9 : saltStep (.messageEncrypt "alice" 71 32 78) t13 t14 = [key3] := by
    unfold t14; rw [saltStep_encTr _ _ _ _ _ _ _ _ _ (by rw [t13_length]; omega), t13_length]; rfl
  rw [s1, s2, s5, s9]; rfl

private theorem saltsAt_take {k : Nat} (hk : k ≤ 10) :
    saltsAt k = DY.Spqr.zeroKey :: ((saltSteps.take 10).take k).flatten := by
  unfold saltsAt; rw [List.take_take, Nat.min_eq_left hk]

theorem saltsAt_3_eq : saltsAt 3 = [DY.Spqr.zeroKey, key0, key1] := by rw [saltsAt_take (by omega), saltSteps_prefix]; rfl
theorem saltsAt_4_eq : saltsAt 4 = [DY.Spqr.zeroKey, key0, key1] := by rw [saltsAt_take (by omega), saltSteps_prefix]; rfl
theorem saltsAt_6_eq : saltsAt 6 = [DY.Spqr.zeroKey, key0, key1, key2] := by rw [saltsAt_take (by omega), saltSteps_prefix]; rfl
theorem saltsAt_10_eq : saltsAt 10 = [DY.Spqr.zeroKey, key0, key1, key2, key3] := by unfold saltsAt; rw [saltSteps_prefix]; rfl

private theorem filter_kind_map_rngEntry {α : Type} (xs : List α) (f : α → DY.Bytes)
    (k : VisEventKind) (hk : (.rng == k) = false) :
    (xs.map fun r => rngEntry (f r)).filter (·.kind == k) = [] := by
  rw [List.filter_eq_nil_iff]; intro _ hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact Bool.eq_false_iff.mp hk

private theorem filter_kind_aliceDraws (done : Option Nat) (rs : List DY.Bytes)
    (k : VisEventKind) (hk : (.rng == k) = false) : (aliceDraws done rs).filter (·.kind == k) = [] := by
  cases rs with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => simp [aliceDraws, rngEntry, hk]
    | cons _ _ =>
      rw [List.filter_eq_nil_iff]; intro x hx
      simp only [aliceDraws, List.mem_cons, List.mem_append, kyberCoinEntries, List.mem_map] at hx
      rcases hx with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact Bool.eq_false_iff.mp hk

private theorem filter_kind_exposures (tr tr' : ExecTrace) (k : VisEventKind) (hk : (.leak == k) = false) :
    (exposures tr tr').filter (·.kind == k) = [] := by
  rw [List.filter_eq_nil_iff]; intro x hx
  rcases List.mem_append.mp hx with h | h <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp h <;>
    (first | unfold pqExposureAt at hj | unfold trExposureAt at hj) <;>
    (split at hj <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> exact Bool.eq_false_iff.mp hk)

private theorem filter_kind_visBetween_nonEnc (k : VisEventKind) (s : Step)
    (tr tr' : ExecTrace) (wrap : Option (Nat × Nat)) (wd : Bool)
    (hrecv : (.recv == k) = false := by rfl) (hrng : (.rng == k) = false := by rfl)
    (hacc : (.accept == k) = false := by rfl) (hleak : (.leak == k) = false := by rfl)
    (hne : ∀ a b c d, s ≠ .messageEncrypt a b c d := by intro _ _ _ _ h; cases h) :
    (visBetween s tr tr' wrap wd).filter (·.kind == k) = [] := by
  unfold visBetween; rw [List.filter_append, filter_kind_exposures tr tr' k hleak, List.append_nil]
  cases s with
  | aliceStart => simp [aliceVis, hrecv, filter_kind_aliceDraws _ _ k hrng]
  | bobStart =>
    simp only [bobVis, List.filter_append, List.filter_cons,
      hrecv, Bool.false_eq_true, ↓reduceIte, filter_kind_map_rngEntry _ _ k hrng, List.nil_append]
    cases receivedPlaintext tr tr' <;> simp [hacc]
  | messageEncrypt a b c d => exact (hne a b c d rfl).elim
  | messageDecrypt _ _ msgIdx | messageDecryptSkipped _ _ msgIdx =>
    simp only [decVis, List.filter_append, filter_kind_map_rngEntry _ _ k hrng, List.append_nil]
    cases tr.getMessageSentAt msgIdx <;> cases receivedPlaintext tr tr' <;> simp [hrecv, hacc]
  | _ => rfl

private theorem filter_kind_encSendBetween (tr tr' : ExecTrace) (wrap : Option (Nat × Nat)) (k : VisEventKind) :
    (encSendBetween tr tr' wrap).filter (·.kind == k) = if (.send == k) then encSendBetween tr tr' wrap else [] := by
  unfold encSendBetween
  cases lastSent tr tr' with
  | none => cases k <;> rfl
  | some _ =>
    rcases wrap with _ | ⟨ekIdx, ctIdx⟩
    · cases k <;> rfl
    · dsimp only; cases tr.getMessageSentAt ekIdx <;> cases tr.getMessageSentAt ctIdx <;> cases k <;> rfl

private theorem filter_send_visBetween_enc (a : Participant) (b c d : Nat)
    (tr tr' : ExecTrace) (wrap : Option (Nat × Nat)) (wd : Bool) :
    (visBetween (.messageEncrypt a b c d) tr tr' wrap wd).filter (·.kind == .send) = encSendBetween tr tr' wrap := by
  unfold visBetween
  rw [List.filter_append, filter_kind_exposures tr tr' .send rfl, List.append_nil, List.filter_append,
    filter_kind_encSendBetween]
  have henc : (encDraws (newRandoms tr tr')).filter (·.kind == .send) = [] := by
    cases newRandoms tr tr' with
    | nil => rfl
    | cons _ _ => simp [encDraws, filter_kind_map_rngEntry _ _ .send rfl]
  rw [henc, List.nil_append]; rfl

private theorem filter_pt_visBetween_enc (a : Participant) (b c d : Nat)
    (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes)
    (wrap : Option (Nat × Nat)) (wd : Bool) :
    (visBetween (.messageEncrypt a b c d) tr (encTr tr me stH st pq) wrap wd).filter (·.kind == .pt) =
      [⟨.pt, [randTerm tr.length 32], .single, none⟩] := by
  unfold visBetween
  rw [List.filter_append, filter_kind_exposures _ _ .pt rfl, List.append_nil, List.filter_append,
    newRandoms_encTr, filter_kind_encSendBetween]; rfl

private theorem t5_getMessageSentAt_25 : t5.getMessageSentAt 25 = some o1.ek := by
  unfold t5 aliceTr aliceTrOpt; dsimp only
  repeat rw [getMessageSentAt_append_of_lt _ _ (by simp only [length_append, t4_length]; omega)]
  convert getMessageSentAt_append_self _ _ using 2; simp only [length_append, t4_length]

private theorem ekTerm_eq_o1_ek : ekTerm = o1.ek := by unfold ekTerm; rw [t5_getMessageSentAt_25]; rfl

private theorem t5_getMessageSentAt_26 : t5.getMessageSentAt 26 = some ctTerm := by
  have h : t5.getMessageSentAt 26 = some o1.ct := by
    unfold t5 aliceTr aliceTrOpt; dsimp only
    repeat rw [getMessageSentAt_append_of_lt _ _ (by simp only [length_append, t4_length]; omega)]
    convert getMessageSentAt_append_self _ _ using 2; simp only [length_append, t4_length]
  unfold ctTerm; rw [h]; rfl

private theorem visSteps_filter_send_prefix :
    (visSteps.take 10).map (fun vs => (vs.filter (·.kind == .send)).flatMap (·.terms)) =
      [[], [ekTerm, ctTerm, msg0Term], [ekTerm, ctTerm, msg1Term],
       [], [], [msgReply0Term], [], [], [], [msg2Term]] := by
  dsimp only [visSteps, List.take, List.map, move0_init, move1_enc0, move2_enc1, move3_bobStart,
    move4_dec1, move5_encReply0, move6_decReply0, move7_leakCkr, move8_leakCks, move9_enc2]
  rw [filter_kind_visBetween_nonEnc .send _ t4, filter_kind_visBetween_nonEnc .send _ t7,
    filter_kind_visBetween_nonEnc .send _ t8, filter_kind_visBetween_nonEnc .send _ t10,
    filter_kind_visBetween_nonEnc .send _ t11, filter_kind_visBetween_nonEnc .send _ t12,
    filter_send_visBetween_enc, filter_send_visBetween_enc, filter_send_visBetween_enc, filter_send_visBetween_enc]
  have ht5_25 : t5.getMessageSentAt 25 = some ekTerm := by rw [t5_getMessageSentAt_25, ekTerm_eq_o1_ek]
  have ht6_25 : t6.getMessageSentAt 25 = some ekTerm := by
    unfold t6; rw [getMessageSentAt_encTr_of_lt _ _ _ _ _ (by rw [t5_length]; omega), ht5_25]
  have ht6_26 : t6.getMessageSentAt 26 = some ctTerm := by
    unfold t6; rw [getMessageSentAt_encTr_of_lt _ _ _ _ _ (by rw [t5_length]; omega), t5_getMessageSentAt_26]
  have hl1 : lastSent t5 t6 = some msg0Term := lastSent_encTr_getD t5 "alice" 30 stA0 key0 (by rw [t5_length])
  have hl2 : lastSent t6 t7 = some msg1Term := lastSent_encTr_getD t6 "alice" 36 stA1 key1 (by rw [t6_length])
  have hl5 : lastSent t9 t10 = some msgReply0Term := lastSent_encTr_getD t9 "bob" 57 stB2 key2 (by rw [t9_length])
  have hl9 : lastSent t13 t14 = some msg2Term := lastSent_encTr_getD t13 "alice" 71 stA4 key3 (by rw [t13_length])
  simp only [encSendBetween, hl1, hl2, hl5, hl9, ht5_25, t5_getMessageSentAt_26, ht6_25, ht6_26]; rfl

private theorem filter_flatMap_flatten {α β : Type} (xss : List (List α)) (p : α → Bool) (f : α → List β) :
    ((xss.flatten).filter p).flatMap f = (xss.map (fun xs => (xs.filter p).flatMap f)).flatten := by
  induction xss with
  | nil => rfl
  | cons _ _ ih => rw [List.flatten_cons, List.filter_append, List.flatMap_append, ih, List.map_cons, List.flatten_cons]

private theorem visAt_filter_flatMap_take {k : Nat} (hk : k ≤ 10) (p : VisEntry → Bool) :
    ((visAt k).filter p).flatMap (·.terms) =
      (((visSteps.take 10).map (fun vs => (vs.filter p).flatMap (·.terms))).take k).flatten := by
  unfold visAt; rw [filter_flatMap_flatten, ← List.map_take, List.take_take, Nat.min_eq_left hk]

theorem sendTerms_visAt_3 : ((visAt 3).filter (·.kind == .send)).flatMap (·.terms) =
      [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term] := by
  rw [visAt_filter_flatMap_take (by omega), visSteps_filter_send_prefix]; rfl
theorem sendTerms_visAt_4 : ((visAt 4).filter (·.kind == .send)).flatMap (·.terms) =
      [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term] := by
  rw [visAt_filter_flatMap_take (by omega), visSteps_filter_send_prefix]; rfl
theorem sendTerms_visAt_6 : ((visAt 6).filter (·.kind == .send)).flatMap (·.terms) =
      [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term, msgReply0Term] := by
  rw [visAt_filter_flatMap_take (by omega), visSteps_filter_send_prefix]; rfl
theorem sendTerms_visAt_10 : ((visAt 10).filter (·.kind == .send)).flatMap (·.terms) =
      [ekTerm, ctTerm, msg0Term, ekTerm, ctTerm, msg1Term, msgReply0Term, msg2Term] := by
  rw [visAt_filter_flatMap_take (by omega), visSteps_filter_send_prefix]; rfl

private theorem visSteps_filter_pt_prefix :
    (visSteps.take 10).map (fun vs => (vs.filter (·.kind == .pt)).flatMap (·.terms)) =
      [[], [m0], [m1], [], [], [m2], [], [], [], [m3]] := by
  dsimp only [visSteps, List.take, List.map, move0_init, move1_enc0, move2_enc1, move3_bobStart,
    move4_dec1, move5_encReply0, move6_decReply0, move7_leakCkr, move8_leakCks, move9_enc2]
  rw [filter_kind_visBetween_nonEnc .pt _ t4, filter_kind_visBetween_nonEnc .pt _ t7,
    filter_kind_visBetween_nonEnc .pt _ t8, filter_kind_visBetween_nonEnc .pt _ t10,
    filter_kind_visBetween_nonEnc .pt _ t11, filter_kind_visBetween_nonEnc .pt _ t12,
    show visBetween _ t5 t6 _ _ = visBetween _ t5 (encTr t5 "alice" 30 stA0 key0) _ _ from rfl, filter_pt_visBetween_enc,
    show visBetween _ t6 t7 _ _ = visBetween _ t6 (encTr t6 "alice" 36 stA1 key1) _ _ from rfl, filter_pt_visBetween_enc,
    show visBetween _ t9 t10 _ _ = visBetween _ t9 (encTr t9 "bob" 57 stB2 key2) _ _ from rfl, filter_pt_visBetween_enc,
    show visBetween _ t13 t14 _ _ = visBetween _ t13 (encTr t13 "alice" 71 stA4 key3) _ _ from rfl, filter_pt_visBetween_enc,
    t5_length, t6_length, t9_length, t13_length]; rfl

theorem plaintextTerms_visAt_3 : plaintextTerms (visAt 3) = [m0, m1] := by
  unfold plaintextTerms; rw [visAt_filter_flatMap_take (by omega), visSteps_filter_pt_prefix]; rfl
theorem plaintextTerms_visAt_4 : plaintextTerms (visAt 4) = [m0, m1] := by
  unfold plaintextTerms; rw [visAt_filter_flatMap_take (by omega), visSteps_filter_pt_prefix]; rfl
theorem plaintextTerms_visAt_6 : plaintextTerms (visAt 6) = [m0, m1, m2] := by
  unfold plaintextTerms; rw [visAt_filter_flatMap_take (by omega), visSteps_filter_pt_prefix]; rfl
theorem plaintextTerms_visAt_10 : plaintextTerms (visAt 10) = [m0, m1, m2, m3] := by
  unfold plaintextTerms; rw [visAt_filter_flatMap_take (by omega), visSteps_filter_pt_prefix]; rfl

private theorem setupTrace_r0Comp_len : (setupTrace r0Comp).length = 22 := by rw [setupTrace_r0Comp, t4_length]

private theorem storedStates_self (r : ProtocolSetup) : storedStates r (setupTrace r) = [] := by
  simp [storedStates, newIndices]

private abbrev TRStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
private abbrev PQStE := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)

private theorem storedStates_append {E1 : Type} [ExecTraceTypes.Has E1] (r : ProtocolSetup) (tr : ExecTrace) (e : E1)
    (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (tr.append e) = storedStates r tr ++ ((projInj e : Option TRStE).map (·.st)).toList := by
  change ((newIndices (setupTrace r) (tr.append e)).filterMap fun i => ((tr.append e).at? i : Option TRStE).map (·.st)) =
    ((newIndices (setupTrace r) tr).filterMap fun i => (tr.at? i : Option TRStE).map (·.st)) ++ _
  exact newIndices_filterMap_at?_append (E2 := TRStE) (setupTrace r) tr e (fun _ o => o.map (·.st)) hle

private theorem storedStates_encTr (r : ProtocolSetup) (tr : ExecTrace) (me : Participant)
    (stH : Nat) (st : TRState) (pq : DY.Bytes) (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (encTr tr me stH st pq) = storedStates r tr ++ [⟨me, encSt st (rnd (tr.length + 1) 32)⟩] := by
  unfold encTr; dsimp only
  repeat rw [storedStates_append _ _ _ (by simp -failIfUnchanged only [length_append]; omega)]
  change ((((((storedStates r tr ++ []) ++ []) ++ []) ++ []) ++ []) ++ [⟨me, encSt st (rnd (tr.length + 1) 32)⟩]) ++ [] = _
  simp only [List.append_nil]

theorem storedStates_trAt_3 : storedStates r0Comp (trAt 3) = [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩] := by
  have hs5 : storedStates r0Comp t5 = [⟨"alice", stA0⟩] := by
    unfold t5 aliceTr aliceTrOpt; dsimp only
    repeat rw [storedStates_append _ _ _ (by simp -failIfUnchanged only [length_append, setupTrace_r0Comp_len, t4_length]; omega)]
    rw [← setupTrace_r0Comp, storedStates_self, setupTrace_r0Comp, t4_length]; rfl
  have hs6 : storedStates r0Comp t6 = [⟨"alice", stA0⟩, ⟨"alice", stA1⟩] := by
    unfold t6; rw [storedStates_encTr _ _ _ _ _ _ (by rw [setupTrace_r0Comp_len, t5_length]; omega), hs5, t5_length]; rfl
  change storedStates r0Comp t7 = _; unfold t7
  rw [storedStates_encTr _ _ _ _ _ _ (by rw [setupTrace_r0Comp_len, t6_length]; omega), hs6, t6_length]; rfl

theorem storedStates_trAt_4 : storedStates r0Comp (trAt 4) =
      [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩] := by
  change storedStates r0Comp t8 = _; unfold t8; dsimp only
  repeat rw [storedStates_append _ _ _ (by simp -failIfUnchanged only [length_append, setupTrace_r0Comp_len, t7_length]; omega)]
  rw [show t7 = trAt 3 from rfl, storedStates_trAt_3]; rfl

theorem storedStates_trAt_6 : storedStates r0Comp (trAt 6) =
      [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩] := by
  have hs9 : storedStates r0Comp t9 = [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩] := by
    unfold t9; dsimp only
    repeat rw [storedStates_append _ _ _ (by simp -failIfUnchanged only [length_append, setupTrace_r0Comp_len, t8_length]; omega)]
    rw [show t8 = trAt 4 from rfl, storedStates_trAt_4]; rfl
  change storedStates r0Comp t10 = _; unfold t10
  rw [storedStates_encTr _ _ _ _ _ _ (by rw [setupTrace_r0Comp_len, t9_length]; omega), hs9, t9_length]; rfl

theorem storedStates_trAt_10 : storedStates r0Comp (trAt 10) =
      [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩,
       ⟨"alice", stA4⟩, ⟨"alice", stA5⟩] := by
  have hs13 : storedStates r0Comp t13 =
      [⟨"alice", stA0⟩, ⟨"alice", stA1⟩, ⟨"alice", stA2⟩, ⟨"bob", stB1⟩, ⟨"bob", stB2⟩, ⟨"bob", stB3⟩, ⟨"alice", stA4⟩] := by
    unfold t13 t12 t11 exposeCksTr exposeCkrTr; dsimp only
    repeat rw [storedStates_append _ _ _ (by simp -failIfUnchanged only [length_append, setupTrace_r0Comp_len, t10_length]; omega)]
    rw [show t10 = trAt 6 from rfl, storedStates_trAt_6]; rfl
  change storedStates r0Comp t14 = _; unfold t14
  rw [storedStates_encTr _ _ _ _ _ _ (by rw [setupTrace_r0Comp_len, t13_length]; omega), hs13, t13_length]; rfl

@[expose] def pqSecretsList : List DY.Bytes :=
  [Comparse.serialize (⟨"alice", ⟨.identity, ikA⟩⟩ : PersistentLocalState.LocalState PQXDHState),
   Comparse.serialize (⟨"bob", ⟨.identity, ikB⟩⟩ : PersistentLocalState.LocalState PQXDHState),
   Comparse.serialize (⟨"bob", ⟨.signedPrekey, spkB⟩⟩ : PersistentLocalState.LocalState PQXDHState),
   Comparse.serialize (⟨"bob", ⟨.pqPrekey, pqskB⟩⟩ : PersistentLocalState.LocalState PQXDHState)]

private theorem storedSecrets_nil : storedSecrets Trace.nil = [] := by rw [storedSecrets, DY.Trace.length_eq_1]; rfl

private theorem storedSecrets_append {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) :
    storedSecrets (tr.append e) = storedSecrets tr ++ ((projInj e : Option PQStE).map fun x => Comparse.serialize x.st).toList := by
  unfold storedSecrets DY.ExecTrace.getLocalStateAt; simp only [Option.map_map]
  exact range_filterMap_at?_append (E2 := PQStE) tr e (fun o => o.map fun x => Comparse.serialize x.st)

private theorem storedSecrets_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : DY.Bytes) :
    storedSecrets (encTr tr me stH st pq) = storedSecrets tr := by
  simp only [encTr, storedSecrets_append]; repeat erw [List.append_nil]

theorem storedSecrets_trAt_3 : storedSecrets (trAt 3) = pqSecretsList := by
  have hs4 : storedSecrets t4 = pqSecretsList := by
    rw [t4_eq_pure]
    simp only [t4Pure, t3Pure, t2Pure, t1Pure, registerIdentityTr, genSignedPrekeyTr, genPQPrekeyTr,
      storedSecrets_append, storedSecrets_nil, length_append, DY.Trace.length_eq_1]; rfl
  change storedSecrets t7 = _; unfold t7 t6 t5 aliceTr aliceTrOpt; simp only [storedSecrets_encTr, storedSecrets_append, hs4]; rfl

theorem storedSecrets_trAt_4 : storedSecrets (trAt 4) = pqSecretsList := by
  change storedSecrets t8 = _; unfold t8; simp only [storedSecrets_append]; rw [show t7 = trAt 3 from rfl, storedSecrets_trAt_3]; rfl

theorem storedSecrets_trAt_6 : storedSecrets (trAt 6) = pqSecretsList := by
  change storedSecrets t10 = _; unfold t10 t9; simp only [storedSecrets_encTr, storedSecrets_append]
  rw [show t8 = trAt 4 from rfl, storedSecrets_trAt_4]; rfl

theorem storedSecrets_trAt_10 : storedSecrets (trAt 10) = pqSecretsList := by
  change storedSecrets t14 = _; unfold t14 t13 t12 t11 exposeCksTr exposeCkrTr
  simp only [storedSecrets_encTr, storedSecrets_append]; rw [show t10 = trAt 6 from rfl, storedSecrets_trAt_6]; rfl

/-! ## `bobDoneBaseKeys`, `storedRatchetKeys`, and `whisperTrials` -/

private theorem bobDoneBaseKeys_nil : bobDoneBaseKeys Trace.nil = [] := by
  rw [bobDoneBaseKeys, DY.Trace.length_eq_1]; rfl

private theorem bobDoneBaseKeys_append {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) :
    bobDoneBaseKeys (tr.append e) = bobDoneBaseKeys tr ++
      (match (projInj e : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) with
        | some ⟨.BobDone _ _ _ _ _ _ _ ek _ _⟩ => some ek | _ => none).toList := by
  unfold bobDoneBaseKeys; simp only [DY.Trace.getEventAt_eq_1]
  rw [length_append, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, at?_append_self]
  refine congrArg₂ List.append (List.filterMap_congr fun i hi => by rw [at?_append_of_lt tr e (List.mem_range.mp hi)]) ?_
  rcases (projInj e : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | ⟨⟨ev⟩⟩ <;> [rfl; (cases ev <;> rfl)]

theorem bobDoneBaseKeys_trAt_4 : bobDoneBaseKeys (trAt 4) = [x4Rep.ek] := by
  change bobDoneBaseKeys t8 = [ekTerm]; rw [ekTerm_eq_o1_ek]
  have hb4 : bobDoneBaseKeys t4 = [] := by
    rw [t4_eq_pure]
    simp only [t4Pure, t3Pure, t2Pure, t1Pure, registerIdentityTr, genSignedPrekeyTr, genPQPrekeyTr,
      bobDoneBaseKeys_append, bobDoneBaseKeys_nil]; rfl
  unfold t8 t7 t6 t5 encTr aliceTr aliceTrOpt; simp only [bobDoneBaseKeys_append, hb4]; rfl

@[expose] def noSkippedKeyStored (tr : ExecTrace) : Bool :=
  (List.range tr.length).all fun i =>
    match tr.getEventAt TREvent i with | some (.SkippedKeyStored ..) => false | _ => true

private theorem noSkippedKeyStored_nil : noSkippedKeyStored Trace.nil = true := by
  rw [noSkippedKeyStored, DY.Trace.length_eq_1]; rfl

private theorem noSkippedKeyStored_append {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1) :
    noSkippedKeyStored (tr.append e) = (noSkippedKeyStored tr &&
        match (projInj e : Option (ProtocolEvent.ExecEntryT TREvent)) with
        | some ⟨.SkippedKeyStored ..⟩ => false | _ => true) := by
  unfold noSkippedKeyStored; simp only [DY.Trace.getEventAt_eq_1]
  rw [length_append, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, at?_append_self]
  refine congrArg₂ Bool.and ?_ (by rcases (projInj e : Option (ProtocolEvent.ExecEntryT TREvent)) with _ | ⟨⟨ev⟩⟩ <;> [rfl; (cases ev <;> rfl)])
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [at?_append_of_lt tr e (List.mem_range.mp hi)]

theorem noSkippedKeyStored_trAt_4 : noSkippedKeyStored (trAt 4) = true := by
  change noSkippedKeyStored t8 = true
  have hn4 : noSkippedKeyStored t4 = true := by
    rw [t4_eq_pure]
    simp only [t4Pure, t3Pure, t2Pure, t1Pure, registerIdentityTr, genSignedPrekeyTr, genPQPrekeyTr,
      noSkippedKeyStored_append, noSkippedKeyStored_nil]; rfl
  unfold t8 t7 t6 t5 encTr aliceTr aliceTrOpt; simp only [noSkippedKeyStored_append, hn4]; rfl

theorem noSkippedKeyStored_trAt_6 : noSkippedKeyStored (trAt 6) = true := by
  change noSkippedKeyStored t10 = true; unfold t10 t9 encTr; simp only [noSkippedKeyStored_append]
  rw [show t8 = trAt 4 from rfl, noSkippedKeyStored_trAt_4]; rfl

theorem noSkippedKeyStored_trAt_10 : noSkippedKeyStored (trAt 10) = true := by
  change noSkippedKeyStored t14 = true; unfold t14 t13 t12 t11 encTr exposeCksTr exposeCkrTr
  simp only [noSkippedKeyStored_append]; rw [show t10 = trAt 6 from rfl, noSkippedKeyStored_trAt_6]; rfl

@[expose] def storedRatchetKeysNoSkipped (r : ProtocolSetup) (tr : ExecTrace) : List DY.Bytes :=
  (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey)

private theorem noSkipped_filterMap_nil {α : Type} {tr : ExecTrace} (h : noSkippedKeyStored tr = true)
    {g : Nat → Option α}
    (hg : ∀ i, (match tr.getEventAt TREvent i with | some (.SkippedKeyStored ..) => false | _ => true) = true →
      g i = none) :
    (List.range tr.length).filterMap g = [] :=
  List.filterMap_eq_nil_iff.mpr fun i hi => hg i (List.all_eq_true.mp h i hi)

theorem storedRatchetKeys_of_noSkipped {r : ProtocolSetup} {tr : ExecTrace}
    (h : noSkippedKeyStored tr = true) (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg = storedRatchetKeysNoSkipped r tr := by
  unfold storedRatchetKeys storedRatchetKeysNoSkipped
  exact List.append_right_eq_self.mpr (noSkipped_filterMap_nil h fun i ho => by
    rcases hge : tr.getEventAt TREvent i with _ | e <;> [rfl; (cases e <;> simp_all)])

theorem storedRatchetKeys_trAt_4 (msg : TRSignalMsg) :
    storedRatchetKeys r0Comp (trAt 4) msg = storedRatchetKeysNoSkipped r0Comp (trAt 4) :=
  storedRatchetKeys_of_noSkipped noSkippedKeyStored_trAt_4 msg
theorem storedRatchetKeys_trAt_6 (msg : TRSignalMsg) :
    storedRatchetKeys r0Comp (trAt 6) msg = storedRatchetKeysNoSkipped r0Comp (trAt 6) :=
  storedRatchetKeys_of_noSkipped noSkippedKeyStored_trAt_6 msg
theorem storedRatchetKeys_trAt_10 (msg : TRSignalMsg) :
    storedRatchetKeys r0Comp (trAt 10) msg = storedRatchetKeysNoSkipped r0Comp (trAt 10) :=
  storedRatchetKeys_of_noSkipped noSkippedKeyStored_trAt_10 msg

@[expose] def whisperTrialsNoSkipped (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (msg : TRSignalMsg) : List TrialCtx :=
  if msg.version = messageVersion then
    let γ := gamma interp S g
    (availableStates r tr).flatMap fun st =>
      let own := ownKeys r tr st msg
      let chains := (st.toDRState.recv.filter fun c => decide (γ c.ratchetKey = γ msg.ratchetKey)) ++
        match recvChainFor st.toDRState msg.ratchetKey with | some (c, true) => [c] | _ => []
      chains.map fun c =>
        match consumeMessageKey c msg.counter with
        | none => { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey], ownSalts := [], seed? := none }
        | some (seed, c') =>
          { peerIk := st.peerIk, myIk := st.myIk,
            extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter, ownSalts := own, seed? := some seed }
  else []

theorem whisperTrials_of_noSkipped {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} (h : noSkippedKeyStored tr = true) (msg : TRSignalMsg) :
    whisperTrials interp r S g tr msg = whisperTrialsNoSkipped interp r S g tr msg := by
  unfold whisperTrials whisperTrialsNoSkipped; split
  · dsimp only; congr 1; funext st
    rw [noSkipped_filterMap_nil h, List.append_nil]
    · congr 1; congr 1; unfold recvChainFor DY.Libsignal.TripleRatchet.recvHalfStep; dsimp only [TRState.toDRState]
      cases DY.Libsignal.TripleRatchet.findRecvChain st.recv msg.ratchetKey <;>
        cases DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> rfl
    · intro i ho; rcases hge : tr.getEventAt TREvent i with _ | e <;> [rfl; (cases e <;> simp_all)]
  · rfl

theorem whisperTrials_trAt_4 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (msg : TRSignalMsg) :
    whisperTrials interp r0Comp S g (trAt 4) msg = whisperTrialsNoSkipped interp r0Comp S g (trAt 4) msg :=
  whisperTrials_of_noSkipped noSkippedKeyStored_trAt_4 msg
theorem whisperTrials_trAt_6 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (msg : TRSignalMsg) :
    whisperTrials interp r0Comp S g (trAt 6) msg = whisperTrialsNoSkipped interp r0Comp S g (trAt 6) msg :=
  whisperTrials_of_noSkipped noSkippedKeyStored_trAt_6 msg
theorem whisperTrials_trAt_10 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (msg : TRSignalMsg) :
    whisperTrials interp r0Comp S g (trAt 10) msg = whisperTrialsNoSkipped interp r0Comp S g (trAt 10) msg :=
  whisperTrials_of_noSkipped noSkippedKeyStored_trAt_10 msg

end Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
