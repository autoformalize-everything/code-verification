/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
public import Symbolic.Specifications.Refinement.ModelTraces
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Manipulation
public import DyLeanLemmas.DY.Bytes.Basic
public import DyLeanLemmas.DY.Actions.Network
public import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# Shared Clean-Trace Execution Primitives (`CleanTraceKit`)

Consolidates trace-append, `isCurrentSnapshot`, generic `messageEncrypt` (`encTrGen`),
`t4_entry_facts`, and `storedSecrets`/`storedStates`/`setupSent`/`newRandoms` projection lemmas
shared across synthetic clean-prefix proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit

open DY (Bytes ExecTrace Participant Trace Traceful ExecTraceTypes TraceEntryHas)
open DY.Bytes (view?)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Spqr (spqrInit spqrSend spqrRecv spqrChainKey encodeSpqrIndexTerm)
open DY.X25519 (normalizeX25519Key)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain SessionInfo kdfCk isCurrentSnapshot spqrA2B spqrB2A u32Max)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step stepIn newIndices setupTrace storedStates storedSecrets)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs encSt encMsg recvSt rnd registerIdentityTr genSignedPrekeyTr genPQPrekeyTr
   aliceTrOpt skipTr StP StT RndE NetE EvP EvT)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB spkNonce pqskB pqNonce t1 t2 t3 t4 t1_length t2_length t3_length)

/-! ## 1. Trace Append, `at?`, and `stepIn` Primitives -/

theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem le_append_of_le {E : Type} [ExecTraceTypes.Has E] {t1 t2 : ExecTrace}
    (h : t1 ≤ t2) (e : E) : t1 ≤ t2.append e :=
  Trace.le_trans _ _ _ h (Trace.append_le t2 e)

theorem at?_mono {E : Type} [ExecTraceTypes.Has E] {t1 t2 : ExecTrace} {i : Nat} {x : E}
    (hle : t1 ≤ t2) (h : t1.at? i = some x) : t2.at? i = some x := by
  have := Trace.at?_le (EntryT := E) t1 t2 i hle; rwa [h] at this

theorem at?_append_at {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) {i : Nat}
    (hi : tr.length = i) : (tr.append e).at? i = some e := by
  subst hi; exact Trace.at?_append tr e

theorem at?_append_self_proj {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) :
    ((tr.append e).at? tr.length : Option E2) =
      TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) := by
  rw [DY.Trace.append_eq_1]
  have hlt : tr.length < (tr.snoc (TraceEntryHas.inj e)).length := by
    simp only [DY.Trace.length_eq_2, Nat.lt_succ_self]
  simp only [Trace.at?, hlt, ↓reduceDIte, DY.Trace.at_eq_2]

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = tr.at? i := by
  rw [DY.Trace.append_eq_1]
  have hi' : i < (tr.snoc (TraceEntryHas.inj e)).length := by rw [DY.Trace.length_eq_2]; omega
  simp only [Trace.at?, hi, hi', ↓reduceDIte, DY.Trace.at_eq_2, show i ≠ tr.length by omega]

theorem getMessageSentAt_mono {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {i : Nat} {m : Bytes}
    (h : tr₁.getMessageSentAt i = some m) : tr₂.getMessageSentAt i = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1] at h ⊢
  cases h1 : (tr₁.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [h1] at h; cases h
  | some x => rw [at?_mono hle h1]; rw [h1] at h; exact h

theorem runs_cast {α : Type} {x : Traceful α} {tr t1 t2 : ExecTrace} {a1 a2 : α}
    (h : Runs x tr a1 t1) (ha : a1 = a2) (ht : t1 = t2) : Runs x tr a2 t2 := by
  subst ha; subst ht; exact h

theorem stepIn_next (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_isSome (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => ((s.2.run tr).1).isSome) (inst.pf_step x).symm

theorem stepIn_preCond_iff (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    reachability.PreCond (stepIn c x) tr ↔ c.PreCond x tr :=
  (inst.pf_pre x tr).symm.to_iff

/-! ## 2. Generic `messageEncrypt` Trace Execution (`encTrGen`) -/

/-- Trace produced by `TripleRatchet.messageEncrypt me stH cl pqH` from state `st` and PQ salt `pq`. -/
def encTrGen (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState) (pq : Bytes) :
    ExecTrace :=
  let m := rnd tr.length 32
  let coins := rnd (tr.length + 1) cl
  ((((((tr.append (RndE 32)).append (RndE cl)).append
    (NetE (spqrSend st.spqr coins).2.1)).append
    (EvT (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
    (EvT (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pq st.ns
      st.rIdx stH))).append
    (StT me (encSt st coins))).append
    (NetE (encMsg st coins pq m))

theorem encTrGen_length (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) : (encTrGen tr me stH cl st pq).length = tr.length + 7 := by
  dsimp only [encTrGen]; simp only [append_len]

theorem encTrGen_le (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) : tr ≤ encTrGen tr me stH cl st pq := by
  dsimp only [encTrGen]
  iterate 6 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

theorem Runs.messageEncryptGen {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1)).at? pqH = some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH) tr (tr.length + 6)
      (encTrGen tr me stH cl st pq) := by
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine Runs.bind (Runs.getLocalState hst) (Runs.bind (Runs.guard _ hns)
    (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _)
    (Runs.bind (Runs.sendMessage _ _) ?_))))
  have hpq' : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.append (RndE 32)).length cl)).2.1)).at? pqH =
      some (NetE pq) := by rw [append_len]; exact hpq
  refine Runs.bind (Runs.receiveMessage hpq') (Runs.bind (Runs.logEvent _ _)
    (Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _)
    (runs_cast (Runs.sendMessage _ _) ?_ ?_)))
  · simp only [NetE, EvT, StT, append_len, Nat.add_assoc]
  · simp only [encTrGen, encSt, encMsg, RndE, NetE, EvT, StT, append_len]
    dsimp only [kdfCk, spqrSend]

theorem encTrGen_at?_pq (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) {i : Nat} (hi : i = tr.length + 2) :
    (encTrGen tr me stH cl st pq).at? i =
      some (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1) := by
  subst hi; unfold encTrGen; dsimp only
  repeat rw [at?_append_of_lt _ _ (by simp only [append_len]; omega)]
  exact at?_append_at _ _ (by simp only [append_len])

theorem encTrGen_at?_st (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) {i : Nat} (hi : i = tr.length + 5) :
    (encTrGen tr me stH cl st pq).at? i =
      some (StT me (encSt st (rnd (tr.length + 1) cl))) := by
  subst hi; unfold encTrGen; dsimp only
  rw [at?_append_of_lt _ _ (by simp only [append_len]; omega)]
  exact at?_append_at _ _ (by simp only [append_len])

theorem encTrGen_at?_msg (tr : ExecTrace) (me : Participant) (stH cl : Nat) (st : TRState)
    (pq : Bytes) {i : Nat} (hi : i = tr.length + 6) :
    (encTrGen tr me stH cl st pq).at? i =
      some (NetE (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32))) := by
  subst hi; unfold encTrGen; dsimp only
  exact at?_append_at _ _ (by simp only [append_len])

/-! ## 3. Key, SPQR, `skipTr`, and `isCurrentSnapshot` Helpers -/

theorem x25519LowOrder_dhPk (sk : Bytes) :
    DY.Libsignal.TripleRatchet.x25519LowOrder (dhPk sk) = false := by
  have hv : (dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF _
  have hl0 : (dhPk sk).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF _
  have hl : DY.Literal.bytesToLiteral (dhPk sk) = none := by
    dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hl0]
  unfold DY.Libsignal.TripleRatchet.x25519LowOrder normalizeX25519Key; rw [hv, hl]

theorem isCanonicalKey_dhPk (sk : Bytes) :
    DY.Libsignal.PQXDH.isCanonicalKey (dhPk sk) = true := by
  have hv : (dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF _
  have hl : DY.Libsignal.PQXDH.x25519LowOrder (dhPk sk) = false := x25519LowOrder_dhPk sk
  unfold DY.Libsignal.PQXDH.isCanonicalKey; rw [hv, hl]; rfl

theorem bytesToLiteral_spqrSendMsg (st coins : Bytes) :
    DY.Literal.bytesToLiteral (spqrSend st coins).2.2 = none := by
  have hl0 : ((spqrSend st coins).2.2).view? DY.Literal.Literal.SubF = none := by
    dsimp only [spqrSend]; exact DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF _
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hl0]

theorem spqrSend_st_not_init (st coins : Bytes) :
    (spqrSend st coins).1.view? DY.Spqr.InitState.SubF = none := by
  dsimp only [spqrSend]; exact DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _

theorem spqrRecv_init_b2a_1 (authKey msg : Bytes) (hmsg : DY.Literal.bytesToLiteral msg = none) :
    spqrRecv (spqrInit authKey spqrB2A) msg 1 =
      some (recvSt (spqrInit authKey spqrB2A) msg,
        spqrChainKey authKey spqrA2B (encodeSpqrIndexTerm 1)) := by
  unfold spqrRecv DY.Spqr.spqrEmptyMsg; rw [hmsg]
  have hinit : (spqrInit authKey spqrB2A).view? DY.Spqr.InitState.SubF =
      some { authKey := authKey, params := spqrB2A } := by
    dsimp only [spqrInit]; exact DY.BytesView.view_pack _
  rw [hinit]; dsimp only; rw [DY.Spqr.spqrParamsDir?_spqrParams .b2a]; rfl

theorem skipTr_zero (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (c : RecvChain)
    (src : Nat) (n : UInt32) (hz : n.toNat - c.index.toNat = 0) :
    skipTr tr s pk c src n = tr := by
  dsimp only [skipTr]; rw [hz]; simp only [DY.Libsignal.TripleRatchet.logSkippedKeys, Traceful.run_pure]

theorem skipTr_one (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (c : RecvChain)
    (src : Nat) (n : UInt32) (h1 : n.toNat - c.index.toNat = 1) :
    skipTr tr s pk c src n =
      tr.append (EvT (.SkippedKeyStored s pk c.index (kdfCk c.chainKey).2 c.rIdx src)) := by
  dsimp only [skipTr]; rw [h1]; unfold DY.Libsignal.TripleRatchet.logSkippedKeys
  have hlog := Runs.logEvent tr
    (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk c.index (kdfCk c.chainKey).2 c.rIdx src)
  have hp : DY.Libsignal.TripleRatchet.logSkippedKeys s pk c.rIdx src (kdfCk c.chainKey).1
      (c.index + 1) 0 = pure () := rfl
  simp only [hp]; exact (Runs.bind hlog (Runs.pure () _)).2

theorem isCurrentSnapshot_self (tr : ExecTrace) (me : Participant) (st : TRState)
    {k : Nat} (hk : tr.length = k) :
    isCurrentSnapshot (tr.append (StT me st)) k = true := by
  subst hk
  unfold isCurrentSnapshot DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
  rw [Trace.at?_append tr (StT me st), append_len, Nat.sub_self]; rfl

private theorem isCurrentSnapshot_append_gen {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {k : Nat} (e : E)
    (hcur : isCurrentSnapshot tr k = true)
    (hstep : ∀ es, (tr.at? k : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = some es →
      match (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) with
      | some es' => (es'.st.participant != es.st.participant) = true
      | none => True) :
    isCurrentSnapshot (tr.append e) k = true := by
  unfold isCurrentSnapshot DY.Libsignal.TripleRatchet.getStoredLocalStateAt? at hcur ⊢
  cases hst : (tr.at? k :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) with
  | none => rw [hst] at hcur; cases hcur
  | some es =>
    have hk : k < tr.length := by
      have := Trace.at?_eq_some_implies_length_le
        (EntryT := DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState)) tr k
      rwa [hst] at this
    rw [hst] at hcur; rw [at?_mono (Trace.append_le tr e) hst]
    dsimp only [Option.map] at hcur ⊢
    have hsub : (tr.append e).length - (k + 1) = (tr.length - (k + 1)) + 1 := by
      rw [append_len]; omega
    rw [hsub, List.range'_concat, show (k + 1) + 1 * (tr.length - (k + 1)) = tr.length by omega,
        List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true] at hcur ⊢
      intro j hj; rw [at?_append_of_lt tr e (by rw [List.mem_range'_1] at hj; omega)]; exact hcur j hj
    · rw [at?_append_self_proj]
      have hs := hstep es hst
      cases hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) with
      | none => rfl
      | some es' => rw [hproj] at hs; dsimp only at hs ⊢; simp [hs]

theorem isCurrentSnapshot_non {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {k : Nat}
    (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none)
    (hcur : isCurrentSnapshot tr k = true) :
    isCurrentSnapshot (tr.append e) k = true :=
  isCurrentSnapshot_append_gen e hcur fun _ _ => by rw [hnone]; trivial

theorem isCurrentSnapshot_st_ne {tr : ExecTrace} {me me' : Participant} {st st' : TRState} {k : Nat}
    (hst : tr.at? k = some (StT me st)) (hne : (me' != me) = true)
    (hcur : isCurrentSnapshot tr k = true) :
    isCurrentSnapshot (tr.append (StT me' st')) k = true :=
  isCurrentSnapshot_append_gen (StT me' st') hcur fun es hes => by
    rw [hst] at hes; injection hes with h'; subst h'
    change (me' != me) = true; exact hne

/-! ## 4. Setup Trace `t4` Facts & `anyEventOnTrace` Append Helpers -/

theorem aliceTrOpt_le (tr : ExecTrace) (a b : Participant)
    (ikA' ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) :
    tr ≤ aliceTrOpt tr a b ikA' ikBPk spkPk pqPk opkPk := by
  dsimp only [aliceTrOpt]; iterate 8 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

theorem someEventB_nil (p : PQXDHEvent → Bool) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent Trace.nil p = false := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, DY.Trace.length_eq_1]; rfl

theorem someEventB_non {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (p : PQXDHEvent → Bool)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (h : DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent tr p = false) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent (tr.append x) p = false := by
  simp only [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?] at h ⊢
  rw [append_len, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff]
  refine ⟨List.any_eq_false.mpr fun i hi => by
    rw [at?_append_of_lt tr x (List.mem_range.mp hi)]; exact List.any_eq_false.mp h i hi, ?_⟩
  rw [at?_append_self_proj, hnone]

theorem someEventB_ev (tr : ExecTrace) (ev : PQXDHEvent)
    (p : PQXDHEvent → Bool) (hp : p ev = false)
    (h : DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent tr p = false) :
    DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent (tr.append (EvP ev)) p = false := by
  simp only [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?] at h ⊢
  rw [append_len, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff]
  refine ⟨List.any_eq_false.mpr fun i hi => by
    rw [at?_append_of_lt tr (EvP ev) (List.mem_range.mp hi)]; exact List.any_eq_false.mp h i hi, ?_⟩
  rw [Trace.at?_append]; exact hp

theorem t4_entry_facts :
    t1 = registerIdentityTr Trace.nil "alice" ∧
    t2 = registerIdentityTr t1 "bob" ∧
    t3 = genSignedPrekeyTr t2 "bob" ikB ∧
    t4 = genPQPrekeyTr t3 "bob" ikB ∧
    t4.at? 1 = some (EvP (.IdentityRegistered "alice" (dhPk ikA) (DY.Signature.vk ikA) true)) ∧
    t4.at? 4 = some (StP "alice" { kind := .identity, sk := ikA }) ∧
    t4.at? 6 = some (EvP (.IdentityRegistered "bob" (dhPk ikB) (DY.Signature.vk ikB) true)) ∧
    t4.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) ∧
    t4.at? 13 = some (StP "bob" { kind := .signedPrekey, sk := spkB }) ∧
    t4.at? 14 = some (NetE (dhPk spkB)) ∧
    t4.at? 15 = some (NetE (DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)))) ∧
    t4.at? 19 = some (StP "bob" { kind := .pqPrekey, sk := pqskB }) ∧
    t4.at? 20 = some (NetE (kemPk pqskB)) ∧
    t4.at? 21 = some (NetE (DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)))) := by
  have nil_len : (Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  have ht1 : t1 = registerIdentityTr Trace.nil "alice" :=
    (Runs.registerIdentity (by unfold DY.Libsignal.PQXDH.isRegisteredB; rw [someEventB_nil]; rfl)).2
  have ht2 : t2 = registerIdentityTr t1 "bob" := by
    refine (Runs.registerIdentity ?_).2
    unfold DY.Libsignal.PQXDH.isRegisteredB; rw [ht1]; dsimp only [registerIdentityTr]
    rw [someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl
      (someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl (someEventB_nil _)))))]
    rfl
  have hb2 : t2.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) := by
    rw [ht2]; dsimp only [registerIdentityTr]; rw [t1_length]
    exact at?_append_at _ _ (by simp only [append_len, t1_length])
  have ht3 : t3 = genSignedPrekeyTr t2 "bob" ikB := (Runs.genSignedPrekey hb2).2
  have h23 : t2 ≤ t3 := by
    rw [ht3]; dsimp only [genSignedPrekeyTr]; iterate 5 refine le_append_of_le ?_ _
    exact Trace.append_le _ _
  have ht4 : t4 = genPQPrekeyTr t3 "bob" ikB := (Runs.genPQPrekey (at?_mono h23 hb2)).2
  have h12 : t1 ≤ t2 := by
    rw [ht2]; dsimp only [registerIdentityTr]; iterate 4 refine le_append_of_le ?_ _
    exact Trace.append_le _ _
  have h34 : t3 ≤ t4 := by
    rw [ht4]; dsimp only [genPQPrekeyTr]; iterate 5 refine le_append_of_le ?_ _
    exact Trace.append_le _ _
  have h24 : t2 ≤ t4 := Trace.le_trans _ _ _ h23 h34
  have h14 : t1 ≤ t4 := Trace.le_trans _ _ _ h12 h24
  refine ⟨ht1, ht2, ht3, ht4, ?_, ?_, ?_, at?_mono h24 hb2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine at?_mono h14 ?_; rw [ht1]; dsimp only [registerIdentityTr]; rw [nil_len]
    exact at?_mono (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _)
      (at?_append_at _ _ (by simp only [append_len, nil_len]))
  · refine at?_mono h14 ?_; rw [ht1]; dsimp only [registerIdentityTr]; rw [nil_len]
    exact at?_append_at _ _ (by simp only [append_len, nil_len])
  · refine at?_mono h24 ?_; rw [ht2]; dsimp only [registerIdentityTr]; rw [t1_length]
    exact at?_mono (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t1_length]))
  · refine at?_mono h34 ?_; rw [ht3]; dsimp only [genSignedPrekeyTr]; rw [t2_length]
    exact at?_mono (le_append_of_le (Trace.append_le _ _) _)
      (at?_append_at _ _ (by simp only [append_len, t2_length]))
  · refine at?_mono h34 ?_; rw [ht3]; dsimp only [genSignedPrekeyTr]; rw [t2_length]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t2_length]))
  · refine at?_mono h34 ?_; rw [ht3]; dsimp only [genSignedPrekeyTr]; rw [t2_length]
    exact at?_append_at _ _ (by simp only [append_len, t2_length])
  · rw [ht4]; dsimp only [genPQPrekeyTr]; rw [t3_length]
    exact at?_mono (le_append_of_le (Trace.append_le _ _) _)
      (at?_append_at _ _ (by simp only [append_len, t3_length]))
  · rw [ht4]; dsimp only [genPQPrekeyTr]; rw [t3_length]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t3_length]))
  · rw [ht4]; dsimp only [genPQPrekeyTr]; rw [t3_length]
    exact at?_append_at _ _ (by simp only [append_len, t3_length])

/-! ## 5. FilterMap, `storedSecrets`, `storedStates`, `newRandoms`, `setupSent`, and `stateFaithfulBool` -/

private theorem list_filterMap_congr {α β : Type} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
    cases g a <;> simp [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem range_filterMap_at?_append {E1 E2 α : Type}
    [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) (f : Option E2 → Option α) :
    ((List.range (tr.append e).length).filterMap fun i => f ((tr.append e).at? i)) =
      ((List.range tr.length).filterMap fun i => f (tr.at? i)) ++
      (f (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry))).toList := by
  rw [append_len, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, at?_append_self_proj]
  refine congrArg (· ++ _) (list_filterMap_congr fun i hi => ?_)
  rw [at?_append_of_lt tr e (List.mem_range.mp hi)]

theorem newIndices_filterMap_at?_append {E1 E2 α : Type}
    [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr₀ tr : ExecTrace) (e : E1) (f : Nat → Option E2 → Option α)
    (hle : tr₀.length ≤ tr.length) :
    ((newIndices tr₀ (tr.append e)).filterMap fun i => f i ((tr.append e).at? i)) =
      ((newIndices tr₀ tr).filterMap fun i => f i (tr.at? i)) ++
      (f tr.length (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry))).toList := by
  unfold newIndices
  rw [append_len, show tr.length + 1 - tr₀.length = (tr.length - tr₀.length) + 1 by omega,
    List.range'_concat, show tr₀.length + 1 * (tr.length - tr₀.length) = tr.length by omega,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, at?_append_self_proj]
  refine congrArg (· ++ _) (list_filterMap_congr fun i hi => ?_)
  rw [at?_append_of_lt tr e (by have := List.mem_range'.mp hi; omega)]

theorem storedSecrets_append_pub {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) :
    storedSecrets (tr.append e) =
      storedSecrets tr ++
      (((TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState)))).map
        fun x => DY.Comparse.serialize x.st).toList := by
  unfold storedSecrets DY.ExecTrace.getLocalStateAt
  simp only [Option.map_map]
  exact range_filterMap_at?_append
    (E2 := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))
    tr e (fun o => o.map fun x => DY.Comparse.serialize x.st)

theorem storedSecrets_append_non {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    storedSecrets (tr.append e) = storedSecrets tr := by
  rw [storedSecrets_append_pub, hnone]; exact List.append_nil _

theorem storedSecrets_append_st (tr : ExecTrace) (me : Participant) (st : PQXDHState) :
    storedSecrets (tr.append (StP me st)) =
      storedSecrets tr ++
      [DY.Comparse.serialize ({ participant := me, state := st } :
        DY.PersistentLocalState.LocalState PQXDHState)] := by
  rw [storedSecrets_append_pub]; rfl

theorem storedSecrets_encTrGen (tr : ExecTrace) (me : Participant)
    (stH cl : Nat) (st : TRState) (pq : Bytes) :
    storedSecrets (encTrGen tr me stH cl st pq) = storedSecrets tr := by
  unfold encTrGen; dsimp only; repeat rw [storedSecrets_append_non _ _ rfl]

theorem storedStates_append_pub {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (r : ProtocolSetup) (e : E1)
    (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (tr.append e) =
      storedStates r tr ++
      (((TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState)))).map (·.st)).toList := by
  unfold storedStates
  exact newIndices_filterMap_at?_append
    (E2 := DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState))
    (setupTrace r) tr e (fun _ o => o.map (·.st)) hle

theorem storedStates_append_non {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (r : ProtocolSetup) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none)
    (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (tr.append e) = storedStates r tr := by
  rw [storedStates_append_pub tr r e hle, hnone]; exact List.append_nil _

theorem storedStates_append_st (tr : ExecTrace) (r : ProtocolSetup)
    (me : Participant) (st : TRState) (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (tr.append (StT me st)) =
      storedStates r tr ++ [{ participant := me, state := st }] := by
  rw [storedStates_append_pub tr r (StT me st) hle]; rfl

theorem storedStates_encTrGen (r : ProtocolSetup) (tr : ExecTrace) (me : Participant)
    (stH cl : Nat) (st : TRState) (pq : Bytes) (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (encTrGen tr me stH cl st pq) =
      storedStates r tr ++ [⟨me, encSt st (rnd (tr.length + 1) cl)⟩] := by
  unfold encTrGen; dsimp only
  rw [storedStates_append_non _ r _ rfl (by simp only [append_len]; omega),
      storedStates_append_st _ r _ _ (by simp only [append_len]; omega)]
  repeat rw [storedStates_append_non _ r _ rfl (by simp -failIfUnchanged only [append_len]; omega)]

theorem newRandoms_nil_append_non {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Random.ExecEntryT) = none) :
    DY.Libsignal.Composed.Refinement.newRandoms Trace.nil (tr.append e) =
      DY.Libsignal.Composed.Refinement.newRandoms Trace.nil tr := by
  unfold DY.Libsignal.Composed.Refinement.newRandoms
  rw [newIndices_filterMap_at?_append Trace.nil tr e
    (fun i (o : Option DY.Random.ExecEntryT) =>
      o.map fun r => (DY.Libsignal.Composed.Refinement.randTerm i r.length, r.length))
    (by rw [DY.Trace.length_eq_1]; omega), hnone]
  exact List.append_nil _

theorem newRandoms_nil_append_rnd (tr : ExecTrace) (n : Nat) :
    DY.Libsignal.Composed.Refinement.newRandoms Trace.nil (tr.append (RndE n)) =
      DY.Libsignal.Composed.Refinement.newRandoms Trace.nil tr ++ [(rnd tr.length n, n)] := by
  unfold DY.Libsignal.Composed.Refinement.newRandoms
  rw [newIndices_filterMap_at?_append Trace.nil tr (RndE n)
    (fun i (o : Option DY.Random.ExecEntryT) =>
      o.map fun r => (DY.Libsignal.Composed.Refinement.randTerm i r.length, r.length))
    (by rw [DY.Trace.length_eq_1]; omega)]
  rfl

theorem setupSent_at_append_non {E1 : Type} [ExecTraceTypes.Has E1] (tr : ExecTrace) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Network.ExecEntryT) = none) :
    ((newIndices (Trace.nil : ExecTrace) (tr.append e)).filterMap fun i =>
        (tr.append e).getMessageSentAt i) =
      ((newIndices (Trace.nil : ExecTrace) tr).filterMap fun i => tr.getMessageSentAt i) := by
  unfold newIndices
  rw [append_len, DY.Trace.length_eq_1, Nat.sub_zero, Nat.sub_zero, List.range'_concat,
    Nat.zero_add, Nat.one_mul, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (tr.append e).getMessageSentAt tr.length = none := by
    rw [DY.Trace.getMessageSentAt_eq_1, at?_append_self_proj, hnone]
  rw [hlast]; simp only [List.append_nil]
  refine list_filterMap_congr fun i hi => ?_
  have hlt : i < tr.length := by have := List.mem_range'.mp hi; omega
  simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt tr e hlt]

theorem setupSent_at_append_net (tr : ExecTrace) (m : Bytes) :
    ((newIndices (Trace.nil : ExecTrace) (tr.append (NetE m))).filterMap fun i =>
        (tr.append (NetE m)).getMessageSentAt i) =
      ((newIndices (Trace.nil : ExecTrace) tr).filterMap fun i => tr.getMessageSentAt i) ++ [m] := by
  unfold newIndices
  rw [append_len, DY.Trace.length_eq_1, Nat.sub_zero, Nat.sub_zero, List.range'_concat,
    Nat.zero_add, Nat.one_mul, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (tr.append (NetE m)).getMessageSentAt tr.length = some m := by
    rw [DY.Trace.getMessageSentAt_eq_1, Trace.at?_append]
  rw [hlast]; refine congrArg (· ++ [m]) (list_filterMap_congr fun i hi => ?_)
  have hlt : i < tr.length := by have := List.mem_range'.mp hi; omega
  simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt tr (NetE m) hlt]

def stateFaithfulBool (ss : List Step) : Bool :=
  (List.range ss.length).all fun i =>
    (List.range ss.length).all fun j =>
      !(decide (i < j)) ||
        match ss[i]?, ss[j]? with
        | some si, some sj =>
          match si.stateLoad?, sj.stateLoad? with
          | some (p1, k1, true), some (p2, k2, _) => !(p1 == p2 && k1 == k2)
          | _, _ => true
        | _, _ => true

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
