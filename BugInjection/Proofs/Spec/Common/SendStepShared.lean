/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.COMPOSED.CompInv
public import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
public import Symbolic.Proofs.Swarm.UA.BI.Step
public import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
public import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import DY.Bytes.Basic
public import DY.ALaCarte.Basic
public import Comparse.Basic
public import DY.Comparse
public import DyLeanLemmas.Comparse.Basic
public import DyLeanLemmas.DY.Comparse
public import DyLeanLemmas.DY.Bytes.Basic
public import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Monad
public import DyLeanLemmas.DY.Trace.Manipulation
public import DyLeanLemmas.DY.Actions.ProtocolEvent
public import DyLeanLemmas.DY.Actions.Random
public import DyLeanLemmas.DY.Actions.Network
public import DyLeanLemmas.DY.Actions.PersistentLocalState
public import DyLeanLemmas.DY.Actions.PersistentGlobalState
import BugInjection.Proofs.Spec.RealPrims.CryptoEval

/-!
# Shared `aliceStart` / `messageEncrypt` Stepping and `MemoInjSubterm` Collision Kit

Consolidates trace-stepping lemmas (`localAliceStartTr`, `localEncTr`, `NoTRState`,
`NoCompOrBreak`, `NoAliceDone`) and parameterized `MemoInjSubterm` prefix-collision bounds
across `[.run ev0]` and `[.run ev0, .run ev1]` for CLI disproof modules.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Common.SendStepShared

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (le_length_aesCbcEncrypt)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (MemoInjGt memoInjGt_concat memoInjGt_hkdfBlock1 memoInjGt_hkdfBlock2
   memoInjGt_hmac memoInjGt_kemPk memoInjGt_lit memoInjGt_of_dhPk
   memoInjGt_pqxdhKdf_none memoInjGt_randTerm memoInjGt_serialize_local_pqxdh
   memoInjGt_serialize_local_tr memoInjGt_serializedIk memoInjGt_spqrInit)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (memoInjGt_dh_of_laws memoInjGt_dhPk_of_laws memoInjGt_kemEncap_snd_of_hooks)

@[expose] public section

/-! ## 1. Basic `gamma'`, `assumedInjective`, HMAC Length & Traceful Helpers -/

theorem bytes_rec_gAll (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (u : DY.Bytes) :
    u.rec (concretizeAll i S g) = gamma' i S g u := rfl

theorem gamma'_randTerm (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts sz : Nat) (hsz : sz ≠ 0) :
    gamma' i S g (randTerm ts sz) =
      { bytes := g.σ ts sz, shape := randTerm ts sz,
        memo := [(randTerm ts sz, randTerm ts sz, g.σ ts sz)] } := by
  simpa [node] using
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_randTerm_nz i S g hsz

local macro "assumedInjective_false_tac" : tactic =>
  `(tactic| (
    rw [DY.BytesView.view?_pack_eq_none DY.Random.Random _,
        DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF _,
        DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF _,
        DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF _,
        DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF _,
        DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF _,
        DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF _,
        DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF _]
    rfl))

theorem assumedInjective_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Literal.Literal.SubF.pack; assumedInjective_false_tac

theorem assumedInjective_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.Concat.Concat.SubF.pack; assumedInjective_false_tac

theorem assumedInjective_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    assumedInjective x.pack = false := by
  unfold assumedInjective DY.TrWire.TrWireMsg.SubF.pack; assumedInjective_false_tac

theorem length_flatMap_toBEBytes4 :
    ∀ l : List (BitVec 32),
      (l.flatMap (ByteSpecs.toBEBytes 4)).length = 4 * l.length
  | [] => rfl
  | _ :: ws => by
    simp only [List.flatMap_cons, List.length_append, ByteSpecs.toBEBytes,
      List.length_ofFn, length_flatMap_toBEBytes4 ws, List.length_cons]
    omega

theorem length_byteSpecs_hmacWith
    (F : ByteSpecs.ShaState → HwBytes → ByteSpecs.ShaState)
    (k m : HwBytes) :
    (ByteSpecs.hmacWith F k m).length = 32 :=
  Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase.length_hmacWith_32 F k m

theorem gamma'_hmac_bytes_len (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a b : DY.Bytes) :
    (gamma' interp S g (DY.Libsignal.TripleRatchet.hmac a b)).bytes.length = 32 := by
  unfold gamma' DY.Libsignal.TripleRatchet.hmac
  rw [show DY.KdfExtract.kdfExtract a b =
      ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)]
  dsimp only [concretizeKdf, node]
  exact length_byteSpecs_hmacWith _ _ _

theorem gamma_hmac_bytes_len (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (a b : DY.Bytes) :
    (gamma interp S g (DY.Libsignal.TripleRatchet.hmac a b)).length = 32 :=
  gamma'_hmac_bytes_len interp S g a b

theorem length_append_entry {T : Type} [DY.ExecTraceTypes.Has T]
    (tr : ExecTrace) (x : T) :
    (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_append_eq_of_eq {T S : Type}
    [DY.ExecTraceTypes.Has T] [DY.ExecTraceTypes.Has S]
    (tr : ExecTrace) (x : S) {i : Nat} (hi : i = tr.length) :
    ((tr.append x).at? i : Option T) =
      DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) := by
  subst hi
  exact Symbolic.Swarm.CREF.at?_append_length tr x

theorem stepIn_next (c : _root_.DY.ReachabilityConfig)
    [i : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (i.pf_step x).symm

theorem stepIn_ok (c : _root_.DY.ReachabilityConfig)
    [i : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (i.pf_step x).symm

theorem matchesEventsAt_run_of_not_rejected
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hNotRej : ¬ RunRejected ev)
    (hM : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hM with
  | run1 hInv hRun hRest => exact ⟨_, _, _, _, _, rfl, rfl, hInv, hRun, hRest⟩
  | run0 _ hRej _ => exact False.elim (hNotRej hRej)

theorem isSome_bind_local {α β : Type} {x : DY.Traceful α}
    {f : α → DY.Traceful β} {tr : ExecTrace}
    (h : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1.isSome = true := by
  rw [run_bind_fst] at h
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at h; cases h
  · rw [hx] at h; exact ⟨a, rfl, h⟩

theorem run_bind_isSome {α β : Type} {x : Traceful α}
    {f : α → Traceful β} {tr : ExecTrace}
    (h : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1.isSome = true ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [CompTrace.run_bind_fst] at h
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at h; cases h
  · refine ⟨a, rfl, ?_, ?_⟩
    · rw [hx] at h; exact h
    · rw [CompTrace.run_bind_snd, hx]

theorem sendMessage_run (t : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage t : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage t : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.NetE t) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem genRand_run (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).1 =
      some (CompTrace.mkRand tr.length n) ∧
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).2.val =
      tr.append (CompTrace.RndE n) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨rfl, rfl⟩

theorem logEvent_tr_run (ev : DY.Libsignal.TripleRatchet.TREvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (CompTrace.TREvE ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨rfl, rfl⟩

theorem logEvent_pq_run (ev : DY.Libsignal.PQXDH.PQXDHEvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (CompTrace.PQEvE ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only
  rw [Traceful.run_pure]
  exact ⟨rfl, rfl⟩

theorem storeLocalState_tr_run (me : Participant)
    (st : DY.Libsignal.TripleRatchet.TRState) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 =
      some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.TRStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem storeLocalState_pq_run (me : Participant)
    (st : DY.Libsignal.PQXDH.PQXDHState) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 =
      some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.PQStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem receiveMessage_run (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 =
      ((tr.at? idx : Option DY.Network.ExecEntryT).map (·.msg)) ∧
    ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1,
    CompTrace.run_bind_fst, CompTrace.run_bind_snd,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact ⟨by cases (tr.at? idx : Option DY.Network.ExecEntryT) <;> rfl,
         by cases (tr.at? idx : Option DY.Network.ExecEntryT) <;> rfl⟩

theorem receiveMessage_some {idx : Nat} {tr : ExecTrace} {msg : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some msg) :
    (tr.at? idx : Option CompTrace.NetEntry) = some ⟨msg⟩ := by
  rw [CompTrace.receiveMessage_fst] at h
  cases he : (tr.at? idx : Option CompTrace.NetEntry) with
  | none => rw [he] at h; cases h
  | some e =>
    rcases e with ⟨m⟩
    rw [he] at h
    injection h with h
    subst h
    rfl

theorem getLocalState_tr_some {me : Participant} {idx : Nat} {tr : ExecTrace}
    {st : DY.Libsignal.TripleRatchet.TRState}
    (h : ((DY.PersistentLocalState.getLocalState me idx :
      Traceful DY.Libsignal.TripleRatchet.TRState).run tr).1 = some st) :
    CompTrace.TRStateStoredAt me st idx tr := by
  rw [CompTrace.getLocalState_tr_fst] at h
  rcases he : (tr.at? idx : Option CompTrace.TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [he] at h; cases h
  · rw [he] at h
    dsimp only at h
    split at h
    · next hp => subst hp; injection h with h; subst h; exact he
    · cases h

theorem guard_some {p : Prop} [Decidable p] {tr : ExecTrace}
    (h : ((_root_.guard p : Traceful Unit).run tr).1.isSome = true) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard at h ⊢
  split at h
  · next hp =>
    rw [ite_eq_left_iff.mpr fun hc => absurd hp hc, Traceful.run_pure]
    exact ⟨hp, rfl⟩
  · rw [Traceful.run_failure] at h; cases h

/-! ## 2. `localAliceStartTr`, `localEncTr`, and Setup Trace Invariants -/

def localAliceStartState (tr : ExecTrace) (b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    DY.Libsignal.TripleRatchet.TRState :=
  let dhsA := randTerm (tr.length + 2) 32
  let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
  { peer := b
    myIk := DY.Libsignal.PQXDH.serializedIk o.ikA
    peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB
    rk := rkA
    dhs := dhsA
    cks := cksA
    ns := 0
    pn := 0
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk
    initiator := true
    rIdx := 1
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }]
    spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }

def localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) : ExecTrace :=
  let dhsA := randTerm (tr.length + 2) 32
  let stA := localAliceStartState tr b o
  ((((((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
    (NetE o.ek)).append (NetE o.ct)).append
    (PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (TREvE (.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk))).append
    (CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append
    (TRStE a stA)

local macro "at?_localAliceStartTr_tac" : tactic =>
  `(tactic| (dsimp only [localAliceStartTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
               (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem newIndices_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newIndices tr (localAliceStartTr tr a b o) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
       tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] := by
  unfold newIndices
  have hlen : (localAliceStartTr tr a b o).length = tr.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  rw [hlen, Nat.add_sub_cancel_left]
  simp [List.range', Nat.add_assoc]

theorem newRandoms_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    newRandoms tr (localAliceStartTr tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32),
       (randTerm (tr.length + 2) 32, 32)] := by
  unfold newRandoms
  rw [newIndices_localAliceStartTr]
  simp only [List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none,
    show ((localAliceStartTr tr a b o).at? tr.length : Option DY.Random.ExecEntryT) =
      some (RndE 32) by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option DY.Random.ExecEntryT) =
      some (RndE 32) by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option DY.Random.ExecEntryT) =
      some (RndE 32) by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac,
    show ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option DY.Random.ExecEntryT) =
      none by at?_localAliceStartTr_tac, RndE]

theorem getEventAt_pq_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 6) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.PQXDH.PQXDHEvent (tr.length + 8) = none := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? tr.length : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option PQXDHEntry) =
        some (PQEvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)) by
          at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option PQXDHEntry) = none by
        at?_localAliceStartTr_tac]

theorem getEventAt_tr_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    let tr' := localAliceStartTr tr a b o
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent tr.length = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 1) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 2) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 3) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 4) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 5) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 6) =
      some (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32)) o.spk) ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 7) = none ∧
    tr'.getEventAt DY.Libsignal.TripleRatchet.TREvent (tr.length + 8) = none := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? tr.length : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 1) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 2) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 3) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 4) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 5) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 6) : Option TREntry) =
        some (TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr.length + 2) 32))
          o.spk)) by at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 7) : Option TREntry) = none by
        at?_localAliceStartTr_tac]
  · rw [DY.Trace.getEventAt_eq_1,
      show ((localAliceStartTr tr a b o).at? (tr.length + 8) : Option TREntry) = none by
        at?_localAliceStartTr_tac]

theorem eventIdx_isAliceDone_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    eventIdx isAliceDone tr (localAliceStartTr tr a b o) = some (tr.length + 5) := by
  unfold eventIdx
  rw [newIndices_localAliceStartTr]
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _, _⟩ := getEventAt_pq_localAliceStartTr tr a b o
  simp [h0, h1, h2, h3, h4, h5, isAliceDone]

theorem aliceVis_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (hb : DY.Libsignal.PQXDH.BundleHandles) :
    aliceVis tr (localAliceStartTr tr a b o) hb =
      { kind := .recv,
        terms := received tr ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm tr.length 32) ::
      (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
        [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  simp [aliceVis, aliceDraws, newRandoms_localAliceStartTr,
    eventIdx_isAliceDone_localAliceStartTr]

theorem exposures_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) :
    exposures tr (localAliceStartTr tr a b o) = [] := by
  unfold exposures
  rw [newIndices_localAliceStartTr]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr a b o
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := getEventAt_tr_localAliceStartTr tr a b o
  simp [pqExposureAt, trExposureAt, p0, p1, p2, p3, p4, p5, p6, p7, p8,
    t0, t1, t2, t3, t4, t5, t6, t7, t8]

theorem bind_aliceHandshake_at_local {Inv : ExecTrace → Prop} {α : Type}
    (a b : DY.Participant) (idStateIdx regIdxB : Nat)
    (bh : DY.Libsignal.PQXDH.BundleHandles)
    {f : DY.Libsignal.PQXDH.AliceHandshakeOut → DY.Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB _vkB spk spkSig pqpk pqpkSig : DY.Bytes)
      (opk : Option DY.Bytes) (_honest : Bool),
      NetMsgAt spk bh.spk tr → NetMsgAt spkSig bh.spkSig tr →
      NetMsgAt pqpk bh.pqpk tr → NetMsgAt pqpkSig bh.pqpkSig tr →
      ((bh.opk = none ∧ opk = none) ∨
        (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run
        ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  rw [run_bind_assoc_snd]; apply bind_getKey_at a idStateIdx .identity tr hInv; intro ikA _
  rw [run_bind_assoc_snd]; apply bind_lookupIdentity_at b regIdxB tr hInv; intro ikB vkB honest _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.spk tr hInv; intro spk hspk _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.spkSig tr hInv; intro spkSig hspkSig _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.pqpk tr hInv; intro pqpk hpq _
  rw [run_bind_assoc_snd]; apply bind_receiveMessage_at bh.pqpkSig tr hInv; intro pqpkSig hpqSig _
  rw [run_bind_assoc_snd]; apply bind_guardP_at _ tr hInv; intro _
  rw [run_bind_assoc_snd]; apply bind_guardP_at _ tr hInv; intro _
  rcases hbh : bh.opk with _ | opkIdx
  · change Inv ((((Pure.pure none : DY.Traceful (Option DY.Bytes)) >>=
      aliceHandshakeJp ikA ikB spk pqpk >>= f).run tr).2.val)
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk none tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig none honest
        hspk hspkSig hpq hpqSig (.inl ⟨hbh, rfl⟩)
  · change Inv ((((DY.Network.receiveMessage opkIdx >>= fun o =>
        (Pure.pure (some o) : DY.Traceful (Option DY.Bytes)) >>=
          aliceHandshakeJp ikA ikB spk pqpk) >>= f).run tr).2.val)
    rw [run_bind_assoc_snd]; apply bind_receiveMessage_at opkIdx tr hInv; intro o hopk _
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk (some o) tr habort fun _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig (some o) honest
        hspk hspkSig hpq hpqSig (.inr ⟨opkIdx, o, hbh, rfl, hopk⟩)

theorem aliceStart_ok_eq_localAliceStartTr {tr : ExecTrace} {a b : DY.Participant}
    {idStateIdx regIdxB : Nat} {bh : DY.Libsignal.PQXDH.BundleHandles}
    (hok : (Step.aliceStart a b idStateIdx regIdxB bh).ok tr = true) :
    ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
      NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
      NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨
        (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
      (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
        localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
  have hnext_eq : (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val :=
    stepIn_next DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idStateIdx, regIdxB, bh) tr
  have hok_eq :
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).1.isSome = true :=
    (stepIn_ok DY.Libsignal.Composed.aliceStart.reachability
      (a, b, idStateIdx, regIdxB, bh) tr).symm.trans hok
  rw [hnext_eq]
  have hP : tr.length + 7 ≤
      ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val.length →
      ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
        NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
        NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
        ((bh.opk = none ∧ opk = none) ∨
          (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
        ((DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val =
          localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
      only [DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at_local
      (Inv := fun t => tr.length + 7 ≤ t.length →
        ∃ ikA ikB spk spkSig pqpk pqpkSig opk,
          NetMsgAt spk bh.spk tr ∧ NetMsgAt spkSig bh.spkSig tr ∧
          NetMsgAt pqpk bh.pqpk tr ∧ NetMsgAt pqpkSig bh.pqpkSig tr ∧
          ((bh.opk = none ∧ opk = none) ∨
            (∃ idx o, bh.opk = some idx ∧ opk = some o ∧ NetMsgAt o idx tr)) ∧
          t = localAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk))
      a b idStateIdx regIdxB bh tr (fun h => by omega)
      (fun h => by simp only [length_append_entry] at h; omega) ?_
    intro ikA ikB _ spk spkSig pqpk pqpkSig opk _ hspk hspkSig hpq hpqSig hopk _
    refine ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk, hspk, hspkSig, hpq, hpqSig, hopk, ?_⟩
    simp only [DY.Libsignal.TripleRatchet.traceLength,
      DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1,
      DY.ProtocolEvent.logEvent_eq_1,
      DY.PersistentLocalState.storeLocalState_eq_1,
      DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, run_bind_fst, run_bind_snd,
      DY.Traceful.run_mk, DY.Traceful.run_pure,
      length_append_entry, Nat.add_assoc]
    rfl
  refine hP ?_
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
    only [DY.Libsignal.Composed.aliceStart_eq_inline] at hok_eq ⊢
  obtain ⟨w, hhs, _⟩ := isSome_bind_local hok_eq
  rw [run_bind_snd, hhs]
  set t_hs := ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.val
  have hle : tr.length ≤ t_hs.length :=
    DY.Trace.length_le _ _
      ((DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.property
  dsimp only
  simp only [DY.Libsignal.TripleRatchet.traceLength,
    DY.Random.genRand_eq_1, DY.Network.sendMessage_eq_1,
    DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, run_bind_fst, run_bind_snd,
    DY.Traceful.run_mk, DY.Traceful.run_pure, length_append_entry]
  omega

theorem runSteps_append_local : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => runSteps_append_local xs ys _

theorem stepsWF_split : ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
    StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr ∧ StepsWF ss₂ (runSteps ss₁ tr)
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: ss₁, ss₂, _, ⟨hp, hl, hrest⟩ =>
    let ⟨h1, h2⟩ := stepsWF_split ss₁ ss₂ _ hrest
    ⟨⟨hp, hl, h1⟩, h2⟩

theorem reachable_of_stepsWF : ∀ (xs : List Step) {tr : ExecTrace},
    tr.Reachable DY.Libsignal.Composed.reachability →
    StepsWF xs tr →
    (runSteps xs tr).Reachable DY.Libsignal.Composed.reachability
  | [], _, hr, _ => hr
  | x :: xs, _, hr, ⟨hp, _, hrest⟩ =>
    reachable_of_stepsWF xs (DY.Trace.Reachable.Step x.toInput hp hr) hrest

theorem step_eq_network_of_invisible {x : Step} (h : x.cls = .invisible) :
    ∃ m, x = .network m := by
  cases x <;> simp_all [Step.cls]

theorem at?_append_other_eq {E E' : Type}
    [DY.ExecTraceTypes.Has E] [DY.ExecTraceTypes.Has E']
    (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option E') = none)
    (j : Nat) : ((tr.append e).at? j : Option E') = (tr.at? j : Option E') := by
  by_cases hj : j < tr.length
  · exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hj
  · by_cases hjeq : j = tr.length
    · subst hjeq
      rw [Symbolic.Swarm.CREF.at?_append_length, hnone,
        Symbolic.Swarm.CREF.at?_ge_length tr (Nat.le_refl _)]
    · have hlen : (tr.append e).length = tr.length + 1 := length_append_entry tr e
      rw [Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by omega),
        Symbolic.Swarm.CREF.at?_ge_length tr (by omega)]

theorem at?_runSteps_invisible {E : Type} [DY.ExecTraceTypes.Has E]
    (hnone : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (⟨m⟩ : DY.Network.ExecEntryT) :
        ExecTrace.Entry) : Option E) = none) :
    ∀ {xs : List Step} (tr : ExecTrace),
      (∀ x ∈ xs, x.cls = .invisible) →
      ∀ j : Nat, ((runSteps xs tr).at? j : Option E) = (tr.at? j : Option E)
  | [], _, _, _ => rfl
  | x :: xs, tr, hinv, j => by
    obtain ⟨m, rfl⟩ := step_eq_network_of_invisible (hinv x List.mem_cons_self)
    simp only [runSteps, Symbolic.Proofs.Swarm.UA.BI.Step.next_network]
    rw [at?_runSteps_invisible hnone _ (fun y hy => hinv y (List.mem_cons_of_mem _ hy)) j,
      at?_append_other_eq tr (⟨m⟩ : DY.Network.ExecEntryT) (hnone m) j]

/-- Generic preservation through `setupTrace r` for any trace invariant preserved by
random draws, network sends, PQXDH state stores, and setup PQXDH events. -/
theorem setupTrace_preserves {P : ExecTrace → Prop}
    (hnil : P DY.Trace.nil)
    (hrnd : ∀ tr n, P tr → P (tr.append (RndE n)))
    (hnet : ∀ tr m, P tr → P (tr.append (NetE m)))
    (hpqSt : ∀ tr me st, P tr → P (tr.append (PQStE me st)))
    (hpqEv : ∀ tr ev,
      (∀ a b ikA ikB spk pq opk ek ct keys,
        ev ≠ .AliceDone a b ikA ikB spk pq opk ek ct keys) →
      (∀ b ik, ev ≠ .CompromisedIK b ik) → ev ≠ .BrokenDH →
      P tr → P (tr.append (PQEvE ev)))
    (r : ProtocolSetup) : P (setupTrace r) := by
  have hgen (n : Nat) : Preserves P (DY.Random.genRand n) :=
    fun tr h => (genRand_run n tr).2 ▸ hrnd tr n h
  have hsend (m : DY.Bytes) : Preserves P (DY.Network.sendMessage m) :=
    fun tr h => (sendMessage_run m tr).2 ▸ hnet tr m h
  have hst (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
      Preserves P (DY.PersistentLocalState.storeLocalState me st) :=
    fun tr h => (storeLocalState_pq_run me st tr).2 ▸ hpqSt tr me st h
  have hlog (ev : DY.Libsignal.PQXDH.PQXDHEvent)
      (h1 : ∀ a b ikA ikB spk pq opk ek ct keys,
        ev ≠ .AliceDone a b ikA ikB spk pq opk ek ct keys)
      (h2 : ∀ b ik, ev ≠ .CompromisedIK b ik) (h3 : ev ≠ .BrokenDH) :
      Preserves P (DY.ProtocolEvent.logEvent ev) :=
    fun tr h => (logEvent_pq_run ev tr).2 ▸ hpqEv tr ev h1 h2 h3 h
  have hgk (p : Participant) (idx : Nat) (k : DY.Libsignal.PQXDH.KeyKind) :
      Preserves P (DY.Libsignal.PQXDH.getKey p idx k) := by
    unfold DY.Libsignal.PQXDH.getKey
    exact Preserves.bind (Preserves.getLocalState_pq p idx) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  have hreg (p : Participant) : Preserves P (DY.Libsignal.PQXDH.registerIdentity p) := by
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
      Preserves.bind (hgen 32) fun _ =>
      Preserves.bind (hlog _ (by simp) (by simp) (by simp)) fun _ =>
      Preserves.bind (hsend _) fun _ => Preserves.bind (hsend _) fun _ => hst p _
  have hspk (b : Participant) (idS : Nat) :
      Preserves P (DY.Libsignal.PQXDH.genSignedPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genSignedPrekey
    exact Preserves.bind (hgk b idS .identity) fun _ =>
      Preserves.bind (hgen 32) fun _ => Preserves.bind (hgen 64) fun _ =>
      Preserves.bind (hlog _ (by simp) (by simp) (by simp)) fun _ =>
      Preserves.bind (hst b _) fun _ =>
      Preserves.bind (hsend _) fun _ => Preserves.bind (hsend _) fun _ => Preserves.pure _
  have hpq (b : Participant) (idS : Nat) :
      Preserves P (DY.Libsignal.PQXDH.genPQPrekey b idS) := by
    unfold DY.Libsignal.PQXDH.genPQPrekey
    exact Preserves.bind (hgk b idS .identity) fun _ =>
      Preserves.bind (hgen 64) fun _ => Preserves.bind (hgen 64) fun _ =>
      Preserves.bind (hlog _ (by simp) (by simp) (by simp)) fun _ =>
      Preserves.bind (hst b _) fun _ =>
      Preserves.bind (hsend _) fun _ => Preserves.bind (hsend _) fun _ => Preserves.pure _
  have hopk (b : Participant) : Preserves P (DY.Libsignal.PQXDH.genOneTimePrekey b) := by
    unfold DY.Libsignal.PQXDH.genOneTimePrekey
    exact Preserves.bind (hgen 32) fun _ =>
      Preserves.bind (hlog _ (by simp) (by simp) (by simp)) fun _ =>
      Preserves.bind (hst b _) fun _ => Preserves.bind (hsend _) fun _ => Preserves.pure _
  have hact : Preserves P (setupAct r.alice r.bob r.withOpk) := by
    unfold setupAct
    refine Preserves.bind (hreg r.alice) fun _ =>
      Preserves.bind (hreg r.bob) fun hB =>
      Preserves.bind (hspk r.bob hB) fun _ =>
      Preserves.bind (hpq r.bob hB) fun _ => ?_
    cases r.withOpk
    · exact Preserves.pure ()
    · simp only [↓reduceIte]
      exact Preserves.bind (hopk r.bob) fun _ => Preserves.pure ()
  exact hact DY.Trace.nil hnil

def NoTRState (tr : ExecTrace) : Prop :=
  ∀ j : Nat, (tr.at? j : Option TRStEntry) = none

theorem noTRState_nil : NoTRState (DY.Trace.nil : ExecTrace) := fun _ =>
  Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])

theorem noTRState_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoTRState tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option TRStEntry) = none) :
    NoTRState (tr.append e) :=
  fun j => (at?_append_other_eq tr e hnone j).trans (h j)

theorem noTRState_setupTrace (r : ProtocolSetup) : NoTRState (setupTrace r) :=
  setupTrace_preserves noTRState_nil
    (fun _ n h => noTRState_append_other h (RndE n) rfl)
    (fun _ m h => noTRState_append_other h (NetE m) rfl)
    (fun _ me st h => noTRState_append_other h (PQStE me st) rfl)
    (fun _ ev _ _ _ h => noTRState_append_other h (PQEvE ev) rfl) r

theorem at?_trSt_localAliceStartTr_of_noTRState {tr : ExecTrace} (htr : NoTRState tr)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option TRStEntry) =
      if j = tr.length + 8 then some (TRStE a (localAliceStartState tr b o)) else none := by
  by_cases hj : j = tr.length + 8
  · subst hj; simp only [↓reduceIte]; at?_localAliceStartTr_tac
  · simp only [hj, ↓reduceIte]
    by_cases hlt : j < tr.length + 8
    · dsimp only [localAliceStartTr]
      rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
          (by simp only [length_append_entry]; omega)]
      repeat rw [at?_append_other_eq _ _ rfl]
      exact htr j
    · rw [Symbolic.Swarm.CREF.at?_ge_length _
        (by dsimp only [localAliceStartTr]; simp only [length_append_entry]; omega)]

def NoCompOrBreak (tr : ExecTrace) : Prop :=
  ∀ j ev, (tr.at? j : Option PQXDHEntry) = some (PQEvE ev) →
    (∀ b ik, ev ≠ .CompromisedIK b ik) ∧ ev ≠ .BrokenDH

theorem noCompOrBreak_nil : NoCompOrBreak (DY.Trace.nil : ExecTrace) := by
  intro j ev h
  rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])] at h
  cases h

theorem noCompOrBreak_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoCompOrBreak tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQXDHEntry) = none) :
    NoCompOrBreak (tr.append e) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [hnone] at hp; cases hp

theorem noCompOrBreak_append_pqEv {tr : ExecTrace} (h : NoCompOrBreak tr)
    (ev₀ : DY.Libsignal.PQXDH.PQXDHEvent)
    (h₀ : (∀ b ik, ev₀ ≠ .CompromisedIK b ik) ∧ ev₀ ≠ .BrokenDH) :
    NoCompOrBreak (tr.append (PQEvE ev₀)) := by
  intro j ev hat
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j ev h0
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    cases hp
    exact h₀

theorem noCompOrBreak_setupTrace (r : ProtocolSetup) : NoCompOrBreak (setupTrace r) :=
  setupTrace_preserves noCompOrBreak_nil
    (fun _ n h => noCompOrBreak_append_other h (RndE n) rfl)
    (fun _ m h => noCompOrBreak_append_other h (NetE m) rfl)
    (fun _ me st h => noCompOrBreak_append_other h (PQStE me st) rfl)
    (fun _ ev _ h2 h3 h => noCompOrBreak_append_pqEv h ev ⟨h2, h3⟩) r

theorem getMessageSentAt_of_netMsgAt {tr : ExecTrace} {idx : Nat} {m : DY.Bytes}
    (h : NetMsgAt m idx tr) : tr.getMessageSentAt idx = some m := by
  rw [DY.Trace.getMessageSentAt_eq_1]
  unfold NetMsgAt at h
  simp [h]

theorem at?_pqSt_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option PQXDHStEntry) =
      (tr.at? j : Option PQXDHStEntry) := by
  dsimp only [localAliceStartTr]
  repeat rw [at?_append_other_eq _ _ rfl]

theorem at?_localAliceStartTr_of_lt {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {j : Nat} (hj : j < tr.length) :
    ((localAliceStartTr tr a b o).at? j : Option E) = (tr.at? j : Option E) := by
  dsimp only [localAliceStartTr]
  repeat rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
    (by simp only [length_append_entry]; omega)]
  exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hj

theorem pqEv_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {k : Nat}
    (hev : (localAliceStartTr tr₁ a b o).EventLoggedAt ev k)
    (hne : ∀ a' b' ikA' ikB' spk' pq' opk' ek' ct' keys',
      ev ≠ .AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys') :
    k < tr₀.length ∧ k < tr₁.length := by
  rw [DY.Trace.EventLoggedAt_eq_1] at hev
  have hk_lt_tr₂ : k < (localAliceStartTr tr₁ a b o).length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length _ hge] at hev; cases hev
  have hlen₂ : (localAliceStartTr tr₁ a b o).length = tr₁.length + 9 := by
    dsimp only [localAliceStartTr]; simp only [length_append_entry]
  have hk_lt_tr₁ : k < tr₁.length := by
    by_contra hge₁
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := getEventAt_pq_localAliceStartTr tr₁ a b o
    simp only [DY.Trace.getEventAt_eq_1] at p0 p1 p2 p3 p4 p5 p6 p7 p8
    have hd : k = tr₁.length ∨ k = tr₁.length + 1 ∨ k = tr₁.length + 2 ∨
        k = tr₁.length + 3 ∨ k = tr₁.length + 4 ∨ k = tr₁.length + 5 ∨
        k = tr₁.length + 6 ∨ k = tr₁.length + 7 ∨ k = tr₁.length + 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (rw [hev] at p0; cases p0) | (rw [hev] at p1; cases p1) |
        (rw [hev] at p2; cases p2) | (rw [hev] at p3; cases p3) |
        (rw [hev] at p4; cases p4) | (rw [hev] at p6; cases p6) |
        (rw [hev] at p7; cases p7) | (rw [hev] at p8; cases p8) |
        (rw [hev] at p5; injection p5 with hp5; exact hne _ _ _ _ _ _ _ _ _ _ hp5)
  have hat₁ : (tr₁.at? k : Option PQXDHEntry) = some (PQEvE ev) := by
    rwa [at?_localAliceStartTr_of_lt tr₁ a b o hk_lt_tr₁] at hev
  have hat₀ : (tr₀.at? k : Option PQXDHEntry) = some (PQEvE ev) := by
    rw [htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k] at hat₁
    exact hat₁
  have hk_lt_tr₀ : k < tr₀.length :=
    Nat.lt_of_not_ge fun hge => by
      rw [Symbolic.Swarm.CREF.at?_ge_length tr₀ hge] at hat₀; cases hat₀
  exact ⟨hk_lt_tr₀, hk_lt_tr₁⟩

theorem randAt_before_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {idx sz : Nat} (hlt₁ : idx < tr₁.length)
    (hr : Symbolic.Swarm.COMPOSED.CompInv.RandAt (localAliceStartTr tr₁ a b o) idx sz) :
    Symbolic.Swarm.COMPOSED.CompInv.RandAt tr₀ idx sz := by
  unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hr ⊢
  rw [at?_localAliceStartTr_of_lt tr₁ a b o hlt₁,
    htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv idx] at hr
  exact hr

theorem pqEv_on_setupTrace_of_localAliceStartTr
    {tr₀ tr₁ : ExecTrace} {pre : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre tr₀)
    (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {ev : DY.Libsignal.PQXDH.PQXDHEvent} {k : Nat}
    (hev : (localAliceStartTr tr₁ a b o).EventLoggedAt ev k)
    (hne : ∀ a' b' ikA' ikB' spk' pq' opk' ek' ct' keys',
      ev ≠ .AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys') :
    tr₀.EventLoggedAt ev k := by
  have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁ a b o hev hne
  rw [DY.Trace.EventLoggedAt_eq_1] at hev ⊢
  rw [at?_localAliceStartTr_of_lt tr₁ a b o hk₁,
    htr₁, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv k] at hev
  exact hev

theorem pqAt_kemPk_eq_setupPublic_6
    {r : ProtocolSetup} {tr₁ : ExecTrace} {pre : List Step}
    (hwf : ProtocolSetupWF r)
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    {sQ : DY.Bytes}
    (hsQ : Symbolic.Swarm.COMPOSED.CompInv.PQAt (localAliceStartTr tr₁ a r.bob o) r.bob sQ) :
    DY.PQKem.kemPk sQ = setupPublic r 6 := by
  obtain ⟨idx, rfl, _, _, hev⟩ := hsQ
  have hat₀ := pqEv_on_setupTrace_of_localAliceStartTr hpre_inv htr₁ a r.bob o hev
    (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)
  rcases Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.setupTrace_eventLoggedAt_cases
      hwf.1 hat₀ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · cases h
  · cases h
  · cases h
  · injection h with _ hpk
  · cases h

def localEncState (st : DY.Libsignal.TripleRatchet.TRState) (coins : DY.Bytes) :
    DY.Libsignal.TripleRatchet.TRState :=
  { st with cks := (DY.Libsignal.TripleRatchet.kdfCk st.cks).1, ns := st.ns + 1,
            spqr := (DY.Spqr.spqrSend st.spqr coins).1 }

def localEncMsg (st : DY.Libsignal.TripleRatchet.TRState)
    (coins pqSalt m : DY.Bytes) : DY.Bytes :=
  let (_, seed) := DY.Libsignal.TripleRatchet.kdfCk st.cks
  let keys := DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed
  let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg
    (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv m)
    (DY.Spqr.spqrSend st.spqr coins).2.2
  DY.Concat.concat wire
    (DY.Libsignal.TripleRatchet.computeMac keys.macKey st.myIk st.peerIk wire)

def localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) : ExecTrace :=
  let m := randTerm tr.length 32
  let coins := randTerm (tr.length + 1) cl
  ((((((tr.append (RndE 32)).append (RndE cl)).append
    (NetE (DY.Spqr.spqrSend st.spqr coins).2.1)).append
    (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
    (TREvE (.MessageKey (st.sessionInfo me) .sender
      (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx))).append
    (TRStE me (localEncState st coins))).append
    (NetE (localEncMsg st coins pqSalt m))

local macro "at?_localEncTr_tac" : tactic =>
  `(tactic| (dsimp only [localEncTr]
             repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
               (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; try omega)]
             rfl))

theorem newIndices_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    newIndices tr (localEncTr tr me stIdx cl st pqSalt) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3,
       tr.length + 4, tr.length + 5, tr.length + 6] := by
  unfold newIndices
  have hlen : (localEncTr tr me stIdx cl st pqSalt).length = tr.length + 7 := by
    dsimp only [localEncTr]; simp only [length_append_entry]
  rw [hlen, Nat.add_sub_cancel_left]
  simp [List.range', Nat.add_assoc]

theorem newRandoms_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    newRandoms tr (localEncTr tr me stIdx cl st pqSalt) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
  unfold newRandoms
  rw [newIndices_localEncTr]
  simp only [List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none,
    show ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option DY.Random.ExecEntryT) =
      some (RndE 32) by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 1) : Option DY.Random.ExecEntryT) =
      some (RndE cl) by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 2) : Option DY.Random.ExecEntryT) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 3) : Option DY.Random.ExecEntryT) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 4) : Option DY.Random.ExecEntryT) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 5) : Option DY.Random.ExecEntryT) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option DY.Random.ExecEntryT) =
      none by at?_localEncTr_tac, RndE]

theorem exposures_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    exposures tr (localEncTr tr me stIdx cl st pqSalt) = [] := by
  unfold exposures
  rw [newIndices_localEncTr]
  have hp : ∀ k, 1 ≤ k → k < 7 →
      ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + k) : Option PQXDHEntry) = none := by
    intro k hk1 hk2
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> at?_localEncTr_tac
  simp only [List.filterMap_cons, List.filterMap_nil, pqExposureAt, trExposureAt,
    DY.Trace.getEventAt_eq_1, hp 1 (by omega) (by omega), hp 2 (by omega) (by omega),
    hp 3 (by omega) (by omega), hp 4 (by omega) (by omega),
    hp 5 (by omega) (by omega), hp 6 (by omega) (by omega),
    show ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option PQXDHEntry) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? tr.length : Option TREntry) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 1) : Option TREntry) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 2) : Option TREntry) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 3) : Option TREntry) =
      some (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
        (randTerm tr.length 32))) by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 4) : Option TREntry) =
      some (TREvE (.MessageKey (st.sessionInfo me) .sender
        (DY.Libsignal.TripleRatchet.kdfCk st.cks).2 pqSalt st.ns st.rIdx stIdx)) by
      at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 5) : Option TREntry) =
      none by at?_localEncTr_tac,
    show ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) : Option TREntry) =
      none by at?_localEncTr_tac, TREvE]
  rfl

theorem lastSent_localEncTr (tr : ExecTrace) (me : DY.Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    lastSent tr (localEncTr tr me stIdx cl st pqSalt) =
      some (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt
        (randTerm tr.length 32)) := by
  unfold lastSent
  have hlen : (localEncTr tr me stIdx cl st pqSalt).length = tr.length + 7 := by
    dsimp only [localEncTr]; simp only [length_append_entry]
  have hlt : tr.length < (localEncTr tr me stIdx cl st pqSalt).length := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
  have hsub : (localEncTr tr me stIdx cl st pqSalt).length - 1 = tr.length + 6 := by omega
  rw [hsub, DY.Trace.getMessageSentAt_eq_1]
  have hat6 : ((localEncTr tr me stIdx cl st pqSalt).at? (tr.length + 6) :
      Option DY.Network.ExecEntryT) =
      some (NetE (localEncMsg st (randTerm (tr.length + 1) cl) pqSalt
        (randTerm tr.length 32))) := by
    at?_localEncTr_tac
  simp [hat6, NetE]

theorem messageEncrypt_ok_eq_localEncTr {tr : ExecTrace}
    {me : DY.Participant} {stIdx cl pqIdx : Nat}
    (hok : (Step.messageEncrypt me stIdx cl pqIdx).ok tr = true)
    (hlok : (Step.messageEncrypt me stIdx cl pqIdx).LocalOk tr) :
    ∃ st : DY.Libsignal.TripleRatchet.TRState,
      (tr.at? stIdx : Option TRStEntry) = some (TRStE me st) ∧
      (cl = 0 ∨ cl = 32 ∨ cl = 64) ∧
      (Step.messageEncrypt me stIdx cl pqIdx).next tr =
        localEncTr tr me stIdx cl st
          (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
  have hnext_eq : (Step.messageEncrypt me stIdx cl pqIdx).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).2.val :=
    stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stIdx, cl, pqIdx) tr
  have hok_eq :
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stIdx cl pqIdx).run tr).1.isSome = true :=
    (stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stIdx, cl, pqIdx) tr).symm.trans hok
  obtain ⟨hcl, hpq_cases⟩ := hlok
  rw [hnext_eq]
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_eq ⊢
  obtain ⟨st, hst, h1, htr1⟩ := run_bind_isSome hok_eq
  rw [CompTrace.getLocalState_tr_snd] at h1 htr1
  have hst_at := getLocalState_tr_some hst
  obtain ⟨_, hgns, h2, htr2⟩ := run_bind_isSome h1
  rw [(guard_some (Option.isSome_iff_exists.mpr ⟨_, hgns⟩)).2] at h2 htr2
  obtain ⟨m, hm, h3, htr3⟩ := run_bind_isSome h2
  have hm_run := genRand_run 32 tr
  have hm_eq : m = randTerm tr.length 32 := by
    rw [hm_run.1] at hm; injection hm with h; exact h.symm
  rw [hm_run.2, hm_eq] at h3 htr3
  set trM := tr.append (RndE 32)
  obtain ⟨coins, hc, h4, htr4⟩ := run_bind_isSome h3
  have hc_run := genRand_run cl trM
  have htrM_len : trM.length = tr.length + 1 := length_append_entry tr _
  have hc_eq : coins = randTerm (tr.length + 1) cl := by
    rw [hc_run.1, htrM_len] at hc; injection hc with h; exact h.symm
  rw [hc_run.2, hc_eq] at h4 htr4
  dsimp only at h4 htr4
  set trC := trM.append (RndE cl)
  obtain ⟨_, hsk, h5, htr5⟩ := run_bind_isSome h4
  rw [(sendMessage_run _ trC).2] at h5 htr5
  obtain ⟨pqSalt, hpq, h6, htr6⟩ := run_bind_isSome h5
  rw [(receiveMessage_run pqIdx _).1] at hpq
  rw [(receiveMessage_run pqIdx _).2] at htr6
  have hpq_eq : pqSalt = (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
    rcases hpq_cases with rfl | rfl
    · unfold encryptOwnSpqrKeyIdx at hpq
      rw [at?_append_eq_of_eq trC _
        (by dsimp only [trC, trM]; simp only [length_append_entry])] at hpq
      injection hpq with h; exact h.symm
    · unfold encryptAbortAfterSpqrIdx at hpq
      rw [Symbolic.Swarm.CREF.at?_ge_length _
        (by dsimp only [trC, trM]; simp only [length_append_entry]; omega)] at hpq
      cases hpq
  rw [hpq_eq] at htr6
  refine ⟨st, hst_at, hcl, ?_⟩
  rw [htr1, htr2, htr3, htr4, htr5, htr6]
  dsimp only [DY.Libsignal.TripleRatchet.logMessageKeyAndStore, DY.Spqr.spqrSend]
  simp only [DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    CompTrace.run_bind_fst, CompTrace.run_bind_snd,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  rfl

def NoAliceDone (tr : ExecTrace) : Prop :=
  ∀ j a b ikA ikB spk pq opk ek ct keys,
    (tr.at? j : Option PQXDHEntry) ≠
      some (PQEvE (.AliceDone a b ikA ikB spk pq opk ek ct keys))

theorem noAliceDone_setupTrace (r : ProtocolSetup) : NoAliceDone (setupTrace r) := by
  have hnil : NoAliceDone (DY.Trace.nil : ExecTrace) := fun j _ _ _ _ _ _ _ _ _ _ h => by
    rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil
      (by simp [DY.Trace.length_eq_1])] at h
    cases h
  have hother {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace}
      (h : NoAliceDone tr) (e : E)
      (hn : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option PQXDHEntry) = none) : NoAliceDone (tr.append e) := by
    intro j a b ikA ikB spk pq opk ek ct keys hat
    rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
    · exact h j a b ikA ikB spk pq opk ek ct keys h0
    · rw [hn] at hp; cases hp
  refine setupTrace_preserves hnil
    (fun _ n h => hother h (RndE n) rfl)
    (fun _ m h => hother h (NetE m) rfl)
    (fun _ me st h => hother h (PQStE me st) rfl)
    (fun _ ev h1 _ _ h j a b ikA ikB spk pq opk ek ct keys hat => ?_) r
  rcases Symbolic.Swarm.COMPOSED.CompTrace.at?_append_cases hat with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h j a b ikA ikB spk pq opk ek ct keys h0
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq] at hp
    injection hp with hp'; injection hp' with hp''
    exact h1 a b ikA ikB spk pq opk ek ct keys hp''

theorem aliceDone_on_tr2_eq
    {r : ProtocolSetup} {tr₁ tr₂ : ExecTrace} {pre mid : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hmid_inv : ∀ x ∈ mid, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (htr₂ : tr₂ = runSteps mid (localAliceStartTr tr₁ a r.bob o))
    {d : Nat} {a' b' : DY.Participant} {ikA' ikB' spk' pq' : DY.Bytes}
    {opk' : Option DY.Bytes} {ek' ct' : DY.Bytes}
    {keys' : DY.Libsignal.PQXDH.HandshakeKeys}
    (hev : tr₂.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d =
      some (.AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys')) :
    ek' = o.ek ∧ ct' = o.ct := by
  rw [DY.Trace.getEventAt_eq_1] at hev
  rw [htr₂, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv d] at hev
  rcases hd_opt : ((localAliceStartTr tr₁ a r.bob o).at? d : Option PQXDHEntry)
    with _ | ⟨⟨ev_d⟩⟩
  · simp [hd_opt] at hev
  · simp only [hd_opt, Option.some.injEq] at hev
    subst hev
    by_cases hd_lt : d < tr₁.length
    · exfalso
      have hat₁ : (tr₁.at? d : Option PQXDHEntry) =
          some (PQEvE (.AliceDone a' b' ikA' ikB' spk' pq' opk' ek' ct' keys')) := by
        rwa [at?_localAliceStartTr_of_lt tr₁ a r.bob o hd_lt] at hd_opt
      rw [htr₁, at?_runSteps_invisible (fun _ => rfl) (setupTrace r) hpre_inv d] at hat₁
      exact noAliceDone_setupTrace r d a' b' ikA' ikB' spk' pq' opk' ek' ct' keys' hat₁
    · have hd_lt2 : d < tr₁.length + 9 := by
        by_contra hge
        rw [Symbolic.Swarm.CREF.at?_ge_length _
          (by dsimp only [localAliceStartTr]; simp only [length_append_entry]; omega)] at hd_opt
        cases hd_opt
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
        getEventAt_pq_localAliceStartTr tr₁ a r.bob o
      simp only [DY.Trace.getEventAt_eq_1] at p0 p1 p2 p3 p4 p5 p6 p7 p8
      have hcases : d = tr₁.length ∨ d = tr₁.length + 1 ∨ d = tr₁.length + 2 ∨
          d = tr₁.length + 3 ∨ d = tr₁.length + 4 ∨ d = tr₁.length + 5 ∨
          d = tr₁.length + 6 ∨ d = tr₁.length + 7 ∨ d = tr₁.length + 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (rw [hd_opt] at p0; cases p0) | (rw [hd_opt] at p1; cases p1) |
          (rw [hd_opt] at p2; cases p2) | (rw [hd_opt] at p3; cases p3) |
          (rw [hd_opt] at p4; cases p4) | (rw [hd_opt] at p6; cases p6) |
          (rw [hd_opt] at p7; cases p7) | (rw [hd_opt] at p8; cases p8) |
          (rw [hd_opt] at p5; simp only [Option.some.injEq] at p5;
            injection p5 with _ _ _ _ _ _ _ hek hct _; exact ⟨hek, hct⟩)

/-! ## 3. Generic `MemoInjSubterm Q` Combinators & `MemoInjGt` Helpers -/

/-- Every `assumedInjective` memo entry `(u, _, bs)` of `t` satisfies `Q u bs.length`. -/
def MemoInjSubterm (Q : DY.Bytes → Nat → Prop) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' interp S g t).memo, assumedInjective x.1 = true → Q x.1 x.2.2.length

theorem memoInjSubterm_of_gt {Q : DY.Bytes → Nat → Prop} {k : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {t : DY.Bytes}
    (hQ : ∀ u n, k < n → Q u n) (h : MemoInjGt interp S g k t) :
    MemoInjSubterm Q interp S g t :=
  fun x hx hinj => hQ x.1 x.2.2.length (h x hx hinj)

theorem memoInjGt_normalizeX25519Key {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk : DY.Bytes}
    (hpk : MemoInjGt interp S g k pk) :
    MemoInjGt interp S g k (DY.X25519.normalizeX25519Key pk) := by
  have hv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  unfold DY.X25519.normalizeX25519Key
  split
  · rename_i v heq
    rw [heq] at hv; simp only at hv; subst hv
    intro x hx hinj
    apply hpk x _ hinj
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_variant_pack]
    exact List.mem_cons_of_mem _ (by simpa [node] using hx)
  · exact hpk

theorem memoInjGt_agree_of_laws {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hpk : MemoInjGt interp S g k pk) (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.X25519.agree pk sk) :=
  memoInjGt_dh_of_laws hlaws hk (memoInjGt_normalizeX25519Key hpk) hsk

theorem memoInjGt_createChain_of_laws {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {rk pk sk : DY.Bytes}
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hrk : MemoInjGt interp S g k rk) (hpk : MemoInjGt interp S g k pk)
    (hsk : MemoInjGt interp S g k sk) :
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).1 ∧
    MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.createChain rk pk sk).2 := by
  have hprk := memoInjGt_hmac hk hrk (memoInjGt_agree_of_laws hlaws hk hpk hsk)
  have hinfo : MemoInjGt interp S g k (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") :=
    memoInjGt_lit interp S g k _
  exact ⟨memoInjGt_hkdfBlock1 hk hprk hinfo, memoInjGt_hkdfBlock2 hk hprk hinfo⟩

theorem memoInjGt_localAliceStartState_of_laws {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (tr : ExecTrace) (a b : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (hlaws : ExternCryptoLawsHold interp) (hk : k < 32)
    (hikA : MemoInjGt interp S g k o.ikA) (hikB : MemoInjGt interp S g k o.ikB)
    (hspk : MemoInjGt interp S g k o.spk)
    (hrk : MemoInjGt interp S g k o.keys.rk) (hck : MemoInjGt interp S g k o.keys.ck)
    (hpqr : MemoInjGt interp S g k o.keys.pqr)
    (hdhsA : MemoInjGt interp S g k (randTerm (tr.length + 2) 32)) :
    MemoInjGt interp S g k
      (DY.Comparse.serialize
        (⟨a, localAliceStartState tr b o⟩ :
          DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) := by
  have hcc := memoInjGt_createChain_of_laws hlaws hk hrk hspk hdhsA
  refine memoInjGt_serialize_local_tr (memoInjGt_serializedIk hikA)
    (memoInjGt_serializedIk hikB) hcc.1 hdhsA hcc.2
    (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hk hdhsA) hrk)
    (memoInjGt_spqrInit hpqr (memoInjGt_lit interp S g k _)) (fun d hd => ?_)
  simp only [localAliceStartState, List.mem_singleton] at hd
  subst hd
  exact ⟨hspk, hck⟩

theorem memoInjGt_setupRandAt {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (hk : k < 32) (hwf : ProtocolSetupWF r) (hcompat : GhostAndSemMatchSetup interp r S g)
    {idx sz : Nat} (hsz : sz = 32 ∨ sz = 64)
    (hrand : Symbolic.Swarm.COMPOSED.CompInv.RandAt (setupTrace r) idx sz) :
    MemoInjGt interp S g k (randTerm idx sz) := by
  have hlt : idx < (setupTrace r).length :=
    Nat.lt_of_not_ge fun hge => by
      unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hrand
      rw [Symbolic.Swarm.CREF.at?_ge_length (setupTrace r) hge] at hrand
      cases hrand
  have hni : idx ∈ newIndices DY.Trace.nil (setupTrace r) := by
    unfold newIndices
    rw [show (DY.Trace.nil : ExecTrace).length = 0 by simp [DY.Trace.length_eq_1], Nat.sub_zero]
    exact List.mem_range'.mpr ⟨idx, hlt, by omega⟩
  have hmem_sr : (idx, sz) ∈ setupRandomsAt r := by
    unfold setupRandomsAt
    refine List.mem_filterMap.mpr ⟨idx, hni, ?_⟩
    unfold Symbolic.Swarm.COMPOSED.CompInv.RandAt at hrand
    simp [hrand]
  have hgt : k < (g.σ idx sz).length := by
    rw [hcompat.1 (idx, sz) hmem_sr, hwf.2.1 (idx, sz) hmem_sr]
    rcases hsz with rfl | rfl <;> omega
  exact memoInjGt_randTerm (.inr hgt)

theorem setup_pqSt_memoInjGt {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    (hk : k < 32) (hwf : ProtocolSetupWF r) (hcompat : GhostAndSemMatchSetup interp r S g)
    (hreach₀ : (setupTrace r).Reachable reachability)
    {i : Nat} {p : Participant} {st : DY.Libsignal.PQXDH.PQXDHState}
    (hat₀ : ((setupTrace r).at? i : Option PQXDHStEntry) = some ⟨⟨p, st⟩⟩) :
    MemoInjGt interp S g k (DY.Comparse.serialize (⟨p, st⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)) := by
  have hkind :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable (setupTrace r) hreach₀).stOK
      p st i hat₀
  apply memoInjGt_serialize_local_pqxdh
  rcases st with ⟨kind, sk⟩
  cases kind <;> obtain ⟨idx, rfl, hr, _⟩ := hkind
  · exact memoInjGt_setupRandAt hk hwf hcompat (.inl rfl) hr
  · exact memoInjGt_setupRandAt hk hwf hcompat (.inl rfl) hr
  · exact memoInjGt_setupRandAt hk hwf hcompat (.inr rfl) hr
  · exact memoInjGt_setupRandAt hk hwf hcompat (.inl rfl) hr

theorem memoInjGt_kemEncap_fst_of_hooks {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat} {pk e : DY.Bytes}
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 1568) (hpk_len : (gamma interp S g pk).length = 1568)
    (hpk : MemoInjGt interp S g k pk) (he : MemoInjGt interp S g k e) :
    MemoInjGt interp S g k (DY.PQKem.kemEncap pk e).1 := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show (DY.PQKem.kemEncap pk e).1 =
      ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKemEncap interp) (concretizeAll interp S g)] at hx
  dsimp only [concretizeKemEncap] at hx
  split_ifs at hx with helen
  · simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_append, bytes_rec_gAll] at hx
    rcases hx with rfl | hxpk | hxe
    · let pkV : List.Vector (BitVec 8) 1568 := ⟨(pk.rec (concretizeAll interp S g)).bytes, hpk_len⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(e.rec (concretizeAll interp S g)).bytes, helen⟩
      change k < (((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [pkV.toList, eV.toList]).getD []).take 1568).length
      have h1 : (W.Q.encaps pkV eV).1.toList.length = 1568 := (W.Q.encaps pkV eV).1.2
      rw [hhooks.2.2.2.2.2.1 pkV eV, Option.getD_some, List.length_take]
      simp only [List.length_append, h1]
      omega
    · exact hpk x hxpk hinj
    · exact he x hxe hinj
  · simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hpk x h hinj) (fun h => he x h hinj)

theorem memoInjSubterm_lit (Q : DY.Bytes → Nat → Prop) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : ByteArray) :
    MemoInjSubterm Q interp S g (({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack) := by
  intro x hx hinj
  rw [show (({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack) =
      DY.Literal.literalToBytes b from rfl,
    Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes] at hx
  simp only [node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  rw [show DY.Literal.literalToBytes b = (({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack)
      from rfl, assumedInjective_lit] at hinj
  cases hinj

theorem memoInjSubterm_randTerm {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {idx sz : Nat} (h : sz = 0 ∨ Q (randTerm idx sz) (g.σ idx sz).length) :
    MemoInjSubterm Q interp S g (randTerm idx sz) := by
  intro x hx _
  by_cases hsz : sz = 0
  · subst hsz
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_randTerm_zero] at hx; cases hx
  · rw [gamma'_randTerm interp S g idx sz hsz] at hx
    rcases List.mem_singleton.mp hx with rfl; exact h.resolve_left hsz

theorem memoInjSubterm_concat {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {a b : DY.Bytes}
    (ha : MemoInjSubterm Q interp S g a) (hb : MemoInjSubterm Q interp S g b) :
    MemoInjSubterm Q interp S g (DY.Concat.concat a b) := by
  intro x hx hinj
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_concat] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.mem_append] at hx
  rcases hx with rfl | hxa | hxb
  · rw [show DY.Concat.concat a b = ({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack
      from rfl, assumedInjective_concat] at hinj; cases hinj
  · exact ha x hxa hinj
  · exact hb x hxb hinj

theorem memoInjSubterm_of_concat {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {a b : DY.Bytes} (h : MemoInjSubterm Q interp S g (DY.Concat.concat a b)) :
    MemoInjSubterm Q interp S g a ∧ MemoInjSubterm Q interp S g b := by
  have hp := Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_concat interp S g a b
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
  exact ⟨fun x hx hinj => h x (by rw [hp]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)) hinj,
    fun x hx hinj => h x (by rw [hp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)) hinj⟩

instance instBytesCompatiblePredMemoInjSubterm (Q : DY.Bytes → Nat → Prop)
    (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    Comparse.BytesCompatiblePred (MemoInjSubterm Q interp S g) where
  pred_empty := memoInjSubterm_lit Q interp S g .empty
  pred_concat _ _ hl hr := memoInjSubterm_concat hl hr
  pred_split buf n hbuf := by
    cases hsp : Comparse.BytesLike.split buf n with
    | none => trivial
    | some p =>
      rw [← DY.Concat.concat_split buf n p.1 p.2 hsp] at hbuf
      exact memoInjSubterm_of_concat hbuf
  pred_fromByteArray b := memoInjSubterm_lit Q interp S g b

theorem memoInjSubterm_serialize_local_tr {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ls : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState}
    (hmyIk : MemoInjSubterm Q interp S g ls.state.myIk)
    (hpeerIk : MemoInjSubterm Q interp S g ls.state.peerIk)
    (hrk : MemoInjSubterm Q interp S g ls.state.rk)
    (hdhs : MemoInjSubterm Q interp S g ls.state.dhs)
    (hcks : MemoInjSubterm Q interp S g ls.state.cks)
    (hsid : MemoInjSubterm Q interp S g ls.state.sid)
    (hspqr : MemoInjSubterm Q interp S g ls.state.spqr)
    (hrecv : ∀ d ∈ ls.state.recv,
      MemoInjSubterm Q interp S g d.ratchetKey ∧
      MemoInjSubterm Q interp S g d.chainKey) :
    MemoInjSubterm Q interp S g (DY.Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1,
    ← Comparse.ExtensibleMessageFormat.wf_eq _ (MemoInjSubterm Q interp S g) ls]
  simpa [DY.Comparse.ParseableSerializeable.mf, DY.Comparse.ParseableSerializeableNE.mf,
    hmyIk, hpeerIk, hrk, hdhs, hcks, hsid, hspqr] using hrecv

theorem memoInjSubterm_hmac {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {a b : DY.Bytes} (h32 : ∀ u, Q u 32)
    (ha : MemoInjSubterm Q interp S g a) (hb : MemoInjSubterm Q interp S g b) :
    MemoInjSubterm Q interp S g (DY.Libsignal.TripleRatchet.hmac a b) := by
  intro x hx hinj
  unfold gamma' DY.Libsignal.TripleRatchet.hmac at hx
  rw [show DY.KdfExtract.kdfExtract a b =
      ({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeKdf interp) (concretizeAll interp S g)] at hx
  simp only [concretizeKdf, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxa | hxb
  · dsimp only; rw [length_byteSpecs_hmacWith]; exact h32 _
  · exact ha x hxa hinj
  · exact hb x hxb hinj

theorem memoInjSubterm_hkdfBlock1 {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {prk info : DY.Bytes} (h32 : ∀ u, Q u 32)
    (hprk : MemoInjSubterm Q interp S g prk)
    (hinfo : MemoInjSubterm Q interp S g info) :
    MemoInjSubterm Q interp S g (DY.Libsignal.TripleRatchet.hkdfBlock1 prk info) :=
  memoInjSubterm_hmac h32 hprk (memoInjSubterm_concat hinfo (memoInjSubterm_lit Q interp S g _))

theorem memoInjSubterm_hkdfBlock2 {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {prk info : DY.Bytes} (h32 : ∀ u, Q u 32)
    (hprk : MemoInjSubterm Q interp S g prk)
    (hinfo : MemoInjSubterm Q interp S g info) :
    MemoInjSubterm Q interp S g (DY.Libsignal.TripleRatchet.hkdfBlock2 prk info) :=
  memoInjSubterm_hmac h32 hprk
    (memoInjSubterm_concat (memoInjSubterm_hkdfBlock1 h32 hprk hinfo)
      (memoInjSubterm_concat hinfo (memoInjSubterm_lit Q interp S g _)))

theorem memoInjSubterm_hkdfBlock3 {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {prk info : DY.Bytes} (h32 : ∀ u, Q u 32)
    (hprk : MemoInjSubterm Q interp S g prk)
    (hinfo : MemoInjSubterm Q interp S g info) :
    MemoInjSubterm Q interp S g (DY.Libsignal.TripleRatchet.hkdfBlock3 prk info) :=
  memoInjSubterm_hmac h32 hprk
    (memoInjSubterm_concat (memoInjSubterm_hkdfBlock2 h32 hprk hinfo)
      (memoInjSubterm_concat hinfo (memoInjSubterm_lit Q interp S g _)))

theorem memoInjSubterm_of_spqrInit {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {a p : DY.Bytes} (h : MemoInjSubterm Q interp S g (DY.Spqr.spqrInit a p)) :
    MemoInjSubterm Q interp S g a ∧ MemoInjSubterm Q interp S g p := by
  have hp : gamma' interp S g (DY.Spqr.spqrInit a p) =
      concretizeSpqrInit S { authKey := a, params := p } (fun y _ => gamma' interp S g y) := by
    unfold gamma' DY.Spqr.spqrInit
    rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)]
  simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at hp
  refine ⟨fun x hx hinj => h x ?_ hinj, fun x hx hinj => h x ?_ hinj⟩
  · rw [hp]; exact List.mem_append_left _ hx
  · rw [hp]; exact List.mem_append_right _ hx

theorem memoInjSubterm_spqrSend {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st coins : DY.Bytes}
    (hst : MemoInjSubterm Q interp S g st)
    (hcoins : MemoInjSubterm Q interp S g coins) :
    MemoInjSubterm Q interp S g (DY.Spqr.spqrSend st coins).1 ∧
    MemoInjSubterm Q interp S g (DY.Spqr.spqrSend st coins).2.1 ∧
    MemoInjSubterm Q interp S g (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hinj
    unfold gamma' DY.Spqr.spqrSend at hx
    dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hst x h hinj) (fun h => hcoins x h hinj)
  · have hv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    unfold DY.Spqr.spqrSend
    dsimp only
    split
    · rename_i a p heq
      rw [heq] at hv; simp only at hv
      have hst' : MemoInjSubterm Q interp S g (DY.Spqr.spqrInit a p) := by
        unfold DY.Spqr.spqrInit DY.Spqr.InitState.SubF.pack
        rwa [hv]
      have ⟨ha, hp⟩ := memoInjSubterm_of_spqrInit hst'
      intro x hx hinj
      unfold gamma' DY.Spqr.spqrChainKey at hx
      rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll interp S g)] at hx
      simp only [concretizeSpqrChainKey, spqrKeyNode, opaqueNode, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
      rcases hx with hxa | hxp | hxi
      · exact ha x hxa hinj
      · exact hp x hxp hinj
      · exact memoInjSubterm_lit Q interp S g _ x hxi hinj
    · intro x hx hinj
      unfold gamma' at hx
      rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)] at hx
      simp only [concretizeSpqrSendKey, spqrKeyNode, opaqueNode, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, bytes_rec_gAll] at hx
      exact hx.elim (fun h => hst x h hinj) (fun h => hcoins x h hinj)
  · intro x hx hinj
    unfold gamma' DY.Spqr.spqrSend at hx
    dsimp only at hx
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)] at hx
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, bytes_rec_gAll] at hx
    exact hx.elim (fun h => hst x h hinj) (fun h => hcoins x h hinj)

theorem memoInjSubterm_symEnc_of_hooks {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {S : OpaqueSymbolSemantics} {g : Ghost} {k iv m : DY.Bytes}
    (hhooks : HooksMatchInterpretation interp W)
    (h16 : ∀ u n, 16 ≤ n → Q u n)
    (hk_len : (gamma interp S g k).length = 32)
    (hiv_len : 16 ≤ (gamma interp S g iv).length)
    (hk : MemoInjSubterm Q interp S g k)
    (hiv : MemoInjSubterm Q interp S g iv)
    (hm : MemoInjSubterm Q interp S g m) :
    MemoInjSubterm Q interp S g (DY.SymEnc.symEnc k iv m) := by
  intro x hx hinj
  unfold gamma' at hx
  rw [show DY.SymEnc.symEnc k iv m =
      ({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeSym interp) (concretizeAll interp S g)] at hx
  simp only [concretizeSym, node, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_cons, List.mem_append, bytes_rec_gAll] at hx
  rcases hx with rfl | hxk | hxiv | hxm
  · have hiv16 : ((gamma interp S g iv).take 16).length = 16 := by
      simp [Nat.min_eq_left hiv_len]
    have henc := hhooks.2.1 (gamma interp S g m) (gamma interp S g k)
      ((gamma interp S g iv).take 16) hk_len hiv16
    change Q _ ((interp aesCbcEncryptSymbol
      [gamma interp S g m, gamma interp S g k, (gamma interp S g iv).take 16]).getD []).length
    rw [henc, Option.getD_some]
    exact h16 _ _ (le_length_aesCbcEncrypt W.C.E _ _ _)
  · exact hk x hxk hinj
  · exact hiv x hxiv hinj
  · exact hm x hxm hinj

theorem memoInjSubterm_trHonestWireMsg {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {rk ct pq : DY.Bytes} {ns pn : UInt32}
    (hrk : MemoInjSubterm Q interp S g rk)
    (hct : MemoInjSubterm Q interp S g ct)
    (hpq : MemoInjSubterm Q interp S g pq) :
    MemoInjSubterm Q interp S g
      (DY.Libsignal.TripleRatchet.trHonestWireMsg rk ns pn ct pq) := by
  intro x hx hinj
  unfold DY.Libsignal.TripleRatchet.trHonestWireMsg at hx
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_trWireMsg] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.mem_append] at hx
  rcases hx with rfl | hxrk | hxct | hxpq
  · rw [show DY.TrWire.trWireMsg DY.Libsignal.TripleRatchet.messageVersion rk ns pn ct pq
        DY.TrWire.canonicalVariation =
      ({ version := DY.Libsignal.TripleRatchet.messageVersion, senderRatchetKey := rk,
         counter := ns, previousCounter := pn, ciphertext := ct, pqRatchet := pq,
         encodingVariation := DY.TrWire.canonicalVariation } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack from rfl, assumedInjective_trWire] at hinj
    cases hinj
  · exact hrk x hxrk hinj
  · exact hct x hxct hinj
  · exact hpq x hxpq hinj

theorem memoInjSubterm_computeMac {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {mk sIk rIk wire : DY.Bytes}
    (h32 : ∀ u, Q u 32) (h8 : ∀ u, Q u 8)
    (hmk : MemoInjSubterm Q interp S g mk)
    (hsIk : MemoInjSubterm Q interp S g sIk)
    (hrIk : MemoInjSubterm Q interp S g rIk)
    (hwire : MemoInjSubterm Q interp S g wire) :
    MemoInjSubterm Q interp S g
      (DY.Libsignal.TripleRatchet.computeMac mk sIk rIk wire) := by
  set inner := DY.Libsignal.TripleRatchet.hmac mk
    (DY.Concat.concat sIk (DY.Concat.concat rIk wire))
  have hinner : MemoInjSubterm Q interp S g inner :=
    memoInjSubterm_hmac h32 hmk
      (memoInjSubterm_concat hsIk (memoInjSubterm_concat hrIk hwire))
  intro x hx hinj
  unfold DY.Libsignal.TripleRatchet.computeMac at hx
  rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_trunc8] at hx
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hx
  rcases hx with rfl | hx_in
  · dsimp only; rw [List.length_take, gamma'_hmac_bytes_len]; exact h8 _
  · exact hinner x hx_in hinj

theorem pendingPreKey_tr2_memoInjSubterm {Q : DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr₁ tr₂ : ExecTrace} {pre mid : List Step}
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hmid_inv : ∀ x ∈ mid, x.cls = .invisible)
    (htr₁ : tr₁ = runSteps pre (setupTrace r))
    (a : DY.Participant) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (htr₂ : tr₂ = runSteps mid (localAliceStartTr tr₁ a r.bob o))
    (hek : MemoInjSubterm Q interp S g o.ek)
    (hct : MemoInjSubterm Q interp S g o.ct)
    {stIdx : Nat} {ek ct : DY.Bytes}
    (hpp : pendingPreKey tr₂ stIdx = some (ek, ct)) :
    MemoInjSubterm Q interp S g ek ∧ MemoInjSubterm Q interp S g ct := by
  unfold pendingPreKey at hpp
  rcases hls : tr₂.getLocalStateAt DY.Libsignal.TripleRatchet.TRState stIdx with _ | ls
  · simp [hls] at hpp
  · simp only [hls] at hpp
    split_ifs at hpp with hdec
    obtain ⟨ev, hev_mem, hev_some⟩ := List.exists_of_findSome?_eq_some hpp
    unfold sessionHandshakeEvents at hev_mem
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hev_mem
    rcases hce : tr₂.getEventAt DY.Libsignal.Composed.ComposedEvent i with _ | ce
    · simp [hce] at hi
    · cases ce with
      | HandshakeSession s d =>
        simp only [hce] at hi
        split_ifs at hi with hs
        cases ev <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hev_some
        obtain ⟨hek_s, hct_s⟩ := hev_some
        obtain ⟨hek_eq, hct_eq⟩ := aliceDone_on_tr2_eq hpre_inv hmid_inv htr₁ a o htr₂ hi
        exact ⟨(hek_s.symm.trans hek_eq) ▸ hek, (hct_s.symm.trans hct_eq) ▸ hct⟩

/-! ## 4. Unified 1-Call and 2-Call `prefixTerms` & `NextEventCollides` Dischargers -/

theorem extract_ev0_aliceStart_gt
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    {ev0 : RunEvent} {addr₀ : CryptoVerification.SignalSession.Address} {pth₀ : String}
    {pre : List Step} {s₀ : Step} {v₀ vis : List VisEntry}
    {initIds : Option BundlePreKeyIds}
    (hlaws : ExternCryptoLawsHold interp)
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 32) (hwf : ProtocolSetupWF r)
    (hcompat : GhostAndSemMatchSetup interp r S g)
    (hgwf : GhostWF g vis) (hv₀_sub : ∀ w ∈ v₀, w ∈ vis)
    (hcmd₀ : ev0.cmd = .init addr₀ pth₀)
    (hno_opk : ev0.input[4]? ≠ some 1)
    (hpre_inv : ∀ x ∈ pre, x.cls = .invisible)
    (hreach₁ : (runSteps pre (setupTrace r)).Reachable reachability)
    (hs₀_pre : s₀.PreCond (runSteps pre (setupTrace r)))
    (hRun₀ : RunMatches interp r S g (runSteps pre (setupTrace r)) s₀ ev0 v₀ initIds) :
    ∃ a idS regB hb ikA ikB spk pqpk,
      let tr₁ := runSteps pre (setupTrace r)
      let o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
      s₀ = .aliceStart a r.bob idS regB hb ∧
      s₀.next tr₁ = localAliceStartTr tr₁ a r.bob o ∧
      (∀ w ∈ v₀, w.kind ≠ .send ∧ w.kind ≠ .pt) ∧
      (gamma interp S g o.pqpk).length = 1568 ∧
      MemoInjGt interp S g k (randTerm tr₁.length 32) ∧
      MemoInjGt interp S g k (randTerm (tr₁.length + 1) 32) ∧
      MemoInjGt interp S g k (randTerm (tr₁.length + 2) 32) ∧
      MemoInjGt interp S g k o.ikA ∧
      MemoInjGt interp S g k o.ikB ∧
      MemoInjGt interp S g k o.spk ∧
      MemoInjGt interp S g k o.pqpk ∧
      MemoInjGt interp S g k o.keys.rk ∧
      MemoInjGt interp S g k o.keys.ck ∧
      MemoInjGt interp S g k o.keys.pqr := by
  set tr₀ := setupTrace r
  set tr₁ := runSteps pre tr₀ with htr₁_def
  have hreach_s₀ : (s₀.next tr₁).Reachable reachability :=
    DY.Trace.Reachable.Step s₀.toInput hs₀_pre hreach₁
  obtain ⟨_, _, hfits₀, hpeer₀, hok₀, _, hv₀_eq, inp₀, drs₀, outs₀, hv₀_split, hinp₀, _⟩ := hRun₀
  rw [hcmd₀] at hfits₀
  cases hs₀_eq : s₀ with
  | aliceStart a b idS regB hb =>
    rw [hs₀_eq] at hpeer₀ hok₀ hv₀_eq hreach_s₀
    have hb_eq : b = r.bob := hpeer₀
    subst hb_eq
    obtain ⟨ikA, ikB, spk, spkSig, pqpk, pqpkSig, opk,
      hspk, hspkSig, hpq, hpqSig, hopk, hnext₀⟩ := aliceStart_ok_eq_localAliceStartTr hok₀
    set o₀ := CompTrace.aliceOut tr₁ ikA ikB spk pqpk opk
    have hreach_la : (localAliceStartTr tr₁ a r.bob o₀).Reachable reachability := by
      rwa [← hnext₀]
    dsimp only [stepView] at hv₀_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok₀ h), hnext₀,
      exposures_localAliceStartTr, List.append_nil] at hv₀_eq
    have hopk_none : opk = none := by
      rcases hopk with ⟨_, hopk_n⟩ | ⟨idx, u, hhb_s, _, hu⟩
      · exact hopk_n
      · exfalso
        have hv_al := hv₀_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o₀ hb)
        rw [hv₀_split] at hv_al
        injection hv_al with hinp_eq _
        have hkind₀ : inputKind ev0 = .recv := by simp [inputKind, hcmd₀]
        rw [hkind₀, hinp_eq] at hinp₀
        have hrec5 : received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList) =
            [spk, spkSig, pqpk, pqpkSig, u] := by
          rw [hhb_s]
          change received tr₁ [hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig, idx] = _
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            getMessageSentAt_of_netMsgAt hspk, getMessageSentAt_of_netMsgAt hspkSig,
            getMessageSentAt_of_netMsgAt hpq, getMessageSentAt_of_netMsgAt hpqSig,
            getMessageSentAt_of_netMsgAt hu]
        have hbm := hinp₀.2
        dsimp only at hbm
        rw [hrec5] at hbm
        exact hno_opk hbm.2.1
    subst hopk_none
    set o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
    have hv₀_al : v₀ =
        { kind := .recv,
          terms := received tr₁ ([hb.spk, hb.spkSig, hb.pqpk, hb.pqpkSig] ++ hb.opk.toList),
          layout := .bundle, anchor := none } ::
        rngEntry (randTerm tr₁.length 32) ::
        (kyberCoinEntries (randTerm (tr₁.length + 1) 32) ++
          [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }]) :=
      hv₀_eq.trans (aliceVis_localAliceStartTr tr₁ a r.bob o hb)
    have hek_gt : MemoInjGt interp S g k (randTerm tr₁.length 32) := by
      have hlen := hgwf.1 _ (hv₀_sub _ (by rw [hv₀_al]; exact List.mem_cons_of_mem _ List.mem_cons_self))
        rfl tr₁.length 32 (by decide) (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hent_gt : MemoInjGt interp S g k (randTerm (tr₁.length + 1) 32) := by
      have hm : (⟨.rng, [randTerm (tr₁.length + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈ v₀ := by
        rw [hv₀_al]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨0, by decide, rfl⟩)))
      have hlen := hgwf.1 _ (hv₀_sub _ hm) rfl (tr₁.length + 1) 32 (by decide)
        (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hdhs_gt : MemoInjGt interp S g k (randTerm (tr₁.length + 2) 32) := by
      have hm : ({ rngEntry (randTerm (tr₁.length + 2) 32) with
          anchor := some (tr₁.length + 5) } : VisEntry) ∈ v₀ := by
        rw [hv₀_al]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
      have hlen := hgwf.1 _ (hv₀_sub _ hm) rfl (tr₁.length + 2) 32 (by decide)
        (List.mem_singleton.mpr rfl)
      exact memoInjGt_randTerm (.inr (by omega))
    have hncb₁ : NoCompOrBreak tr₁ := fun j ev hat => by
      rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv j] at hat
      exact noCompOrBreak_setupTrace r j ev hat
    have hncb₂ : NoCompOrBreak (localAliceStartTr tr₁ a r.bob o) := by
      dsimp only [localAliceStartTr]
      repeat refine noCompOrBreak_append_other ?_ _ rfl
      refine noCompOrBreak_append_pqEv ?_ _ ⟨(fun _ _ h => nomatch h), (fun h => nomatch h)⟩
      repeat refine noCompOrBreak_append_other ?_ _ rfl
      exact hncb₁
    have hrand_gt : ∀ {idx j sz} {ev : DY.Libsignal.PQXDH.PQXDHEvent},
        (sz = 32 ∨ sz = 64) → idx < j →
        Symbolic.Swarm.COMPOSED.CompInv.RandAt (localAliceStartTr tr₁ a r.bob o) idx sz →
        (localAliceStartTr tr₁ a r.bob o).EventLoggedAt ev j →
        (∀ a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys',
          ev ≠ .AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') →
        MemoInjGt interp S g k (randTerm idx sz) := fun hsz hlt hr hev hne => by
      have ⟨_, hk₁⟩ := pqEv_before_localAliceStartTr hpre_inv htr₁_def a r.bob o hev hne
      exact memoInjGt_setupRandAt hk hwf hcompat hsz
        (randAt_before_localAliceStartTr hpre_inv htr₁_def a r.bob o (by omega) hr)
    have had_ev : (localAliceStartTr tr₁ a r.bob o).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys)
        (tr₁.length + 5) := by
      have hp5 := (getEventAt_pq_localAliceStartTr tr₁ a r.bob o).2.2.2.2.2.1
      rw [DY.Trace.getEventAt_eq_1] at hp5
      rw [DY.Trace.EventLoggedAt_eq_1]
      cases hp : ((localAliceStartTr tr₁ a r.bob o).at? (tr₁.length + 5) : Option PQXDHEntry) with
      | none => rw [hp] at hp5; cases hp5
      | some e =>
        rcases e with ⟨ev'⟩
        rw [hp] at hp5; injection hp5 with hev'; subst hev'; rfl
    obtain ⟨_, sA, _, _, hsA_at, hikA_eq, _, _, hbun_ok⟩ :=
      (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach_la).aliceDone
        a r.bob o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys (tr₁.length + 5) had_ev
    have ho_ikA_gt : MemoInjGt interp S g k o.ikA :=
      hikA_eq ▸ memoInjGt_dhPk_of_laws hlaws hk
        (by rcases hsA_at with ⟨_, rfl, hr, hev⟩
            exact hrand_gt (.inl rfl) (by omega) hr hev (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h))
    have ⟨ho_ikB_gt, ho_spk_gt, ho_pqpk_gt, ho_pqpk_len⟩ :
        MemoInjGt interp S g k o.ikB ∧ MemoInjGt interp S g k o.spk ∧
        MemoInjGt interp S g k o.pqpk ∧ (gamma interp S g o.pqpk).length = 1568 := by
      rcases hbun_ok with ⟨sB, sS, sQ, hsB, hikB_eq, hsS, hspk_eq, hsQ, hpq_eq⟩ |
          ⟨j, hj, _⟩ | ⟨j, hj, _⟩
      · refine ⟨hikB_eq ▸ memoInjGt_dhPk_of_laws hlaws hk
            (by rcases hsB with ⟨_, rfl, hr, hev⟩
                exact hrand_gt (.inl rfl) (by omega) hr hev
                  (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)),
          hspk_eq ▸ memoInjGt_dhPk_of_laws hlaws hk
            (by rcases hsS with ⟨_, rfl, hr, _, hev⟩
                exact hrand_gt (.inl rfl) (by omega) hr hev
                  (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)),
          hpq_eq ▸ memoInjGt_kemPk
            (by rcases hsQ with ⟨_, rfl, hr, _, hev⟩
                exact hrand_gt (.inr rfl) (by omega) hr hev
                  (fun _ _ _ _ _ _ _ _ _ _ h => nomatch h)), ?_⟩
        rw [hpq_eq, pqAt_kemPk_eq_setupPublic_6 hwf hpre_inv htr₁_def a o hsQ]
        change (gamma interp S g r.pqpkPubTerm).length = 1568
        rw [hcompat.2.1 r.pqpkPubTerm (by simp)]
        exact hwf.2.2.2.2.1
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).1 r.bob o.ikB rfl)
      · rw [DY.Trace.EventLoggedAt_eq_1] at hj
        exact False.elim ((hncb₂ j _ hj).2 rfl)
    have hkeys_gt := memoInjGt_pqxdhKdf_none hk
      (memoInjGt_agree_of_laws hlaws hk ho_spk_gt (memoInjGt_of_dhPk ho_ikA_gt))
      (memoInjGt_agree_of_laws hlaws hk ho_ikB_gt hek_gt)
      (memoInjGt_agree_of_laws hlaws hk ho_spk_gt hek_gt)
      (memoInjGt_kemEncap_snd_of_hooks hhooks hk ho_pqpk_len ho_pqpk_gt hent_gt)
    have hv₀_not : ∀ w ∈ v₀, w.kind ≠ .send ∧ w.kind ≠ .pt := by
      intro w hw; rw [hv₀_al] at hw
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false,
        kyberCoinEntries, rngEntry] at hw
      rcases hw with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩)
    exact ⟨a, idS, regB, hb, ikA, ikB, spk, pqpk, rfl, hnext₀, hv₀_not, ho_pqpk_len,
      hek_gt, hent_gt, hdhs_gt, ho_ikA_gt, ho_ikB_gt, ho_spk_gt, ho_pqpk_gt,
      hkeys_gt.1, hkeys_gt.2.1, hkeys_gt.2.2⟩
  | _ => rw [hs₀_eq] at hfits₀; cases hfits₀

theorem prefixTerms_memoInjGt_ev0
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    {ev0 : RunEvent} {addr₀ : CryptoVerification.SignalSession.Address} {pth₀ : String}
    {ss : List Step} {vis : List VisEntry}
    (hlaws : ExternCryptoLawsHold interp)
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 32) (hwf : ProtocolSetupWF r)
    (hcmd₀ : ev0.cmd = .init addr₀ pth₀)
    (hnotRej₀ : ¬ RunRejected ev0)
    (hno_opk : ev0.input[4]? ≠ some 1)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis, MemoInjGt interp S g k t := by
  obtain ⟨hcompat, hgwf, ⟨_, hreach₀, hswf, _⟩, hme⟩ := hex
  set tr₀ := setupTrace r
  obtain ⟨pre, s₀, post, v, vs₁, hss_eq₀, hvis_eq₀, hpre_inv, hRun₀, hM₁⟩ :=
    matchesEventsAt_run_of_not_rejected hnotRej₀ hme
  have ⟨hpost_inv, hvs₁_nil⟩ : (∀ x ∈ post, x.cls = .invisible) ∧ vs₁ = [] := by
    cases hM₁ with | nil hp => exact ⟨hp, rfl⟩
  subst hvs₁_nil
  rw [List.append_nil] at hvis_eq₀
  subst hvis_eq₀ hss_eq₀
  set tr₁ := runSteps pre tr₀ with htr₁_def
  obtain ⟨hswf_pre, hs₀_pre, _, _⟩ := stepsWF_split pre (s₀ :: post) tr₀ hswf
  have hreach₁ := reachable_of_stepsWF pre hreach₀ hswf_pre
  obtain ⟨a, idS, regB, hb, ikA, ikB, spk, pqpk, rfl, hnext₀, hv_not, _, _, _, hdhs_gt,
    ho_ikA, ho_ikB, ho_spk, _, hrk, hck, hpqr⟩ :=
    extract_ev0_aliceStart_gt hlaws hhooks hk hwf hcompat hgwf (fun _ h => h)
      hcmd₀ hno_opk hpre_inv hreach₁ hs₀_pre hRun₀
  set o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
  have htr₃_eq : runTrace r (pre ++ Step.aliceStart a r.bob idS regB hb :: post) =
      runSteps post (localAliceStartTr tr₁ a r.bob o) := by
    unfold runTrace; rw [runSteps_append_local]; dsimp only [runSteps]
    rw [← htr₁_def, hnext₀]
  intro t ht
  rw [htr₃_eq] at ht
  set tr₃ := runSteps post (localAliceStartTr tr₁ a r.bob o) with htr₃_def
  unfold prefixTerms principalTerms at ht
  rcases List.mem_append.mp ht with hprin | hpt
  · rcases List.mem_append.mp hprin with h12 | hsec
    · rcases List.mem_append.mp h12 with hsend | hst
      · obtain ⟨w, hw_f, _⟩ := List.mem_flatMap.mp hsend
        obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
        exact False.elim ((hv_not w hw_v).1 (beq_iff_eq.mp hw_k))
      · obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
        obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hls_mem
        unfold ExecTrace.getLocalStateAt at hj
        have hnoTR₁ : NoTRState tr₁ := fun n => by
          rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv n]
          exact noTRState_setupTrace r n
        have hat_tr : (tr₃.at? j : Option TRStEntry) =
            if j = tr₁.length + 8 then some (TRStE a (localAliceStartState tr₁ r.bob o))
            else none := by
          rw [htr₃_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv j,
            at?_trSt_localAliceStartTr_of_noTRState hnoTR₁ a r.bob o j]
        change ((tr₃.at? j : Option TRStEntry).map (·.st)) = some ls at hj
        rw [hat_tr] at hj
        split_ifs at hj with hj8
        · simp only [Option.map_some, Option.some.injEq] at hj; subst hj
          exact memoInjGt_localAliceStartState_of_laws tr₁ a r.bob o hlaws hk
            ho_ikA ho_ikB ho_spk hrk hck hpqr hdhs_gt
        · cases hj
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec
      unfold ExecTrace.getLocalStateAt at hi
      have hat_pq : (tr₃.at? i : Option PQXDHStEntry) = (tr₀.at? i : Option PQXDHStEntry) := by
        rw [htr₃_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv i,
          at?_pqSt_localAliceStartTr tr₁ a r.bob o i,
          htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv i]
      change (((tr₃.at? i : Option PQXDHStEntry).map (·.st)).map DY.Comparse.serialize) =
        some t at hi
      rw [hat_pq] at hi
      rcases hat₀ : (tr₀.at? i : Option PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
      · simp [hat₀] at hi
      · simp only [hat₀, Option.map_some, Option.some.injEq] at hi; subst hi
        exact setup_pqSt_memoInjGt hk hwf hcompat hreach₀ hat₀
  · obtain ⟨w, hw_f, _⟩ := List.mem_flatMap.mp hpt
    obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
    exact False.elim ((hv_not w hw_v).2 (beq_iff_eq.mp hw_k))

theorem prefixTerms_memoInjSubterm_ev0_ev1
    {Q : List VisEntry → DY.Bytes → Nat → Prop}
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {k : Nat}
    {ev0 ev1 : RunEvent}
    {addr₀ addr₁ : CryptoVerification.SignalSession.Address} {pth₀ : String}
    {ss : List Step} {vis : List VisEntry}
    (hlaws : ExternCryptoLawsHold interp)
    (hhooks : HooksMatchInterpretation interp W)
    (hk : k < 32) (hwf : ProtocolSetupWF r)
    (hcmd₀ : ev0.cmd = .init addr₀ pth₀)
    (hnotRej₀ : ¬ RunRejected ev0)
    (hno_opk : ev0.input[4]? ≠ some 1)
    (hcmd₁ : ev1.cmd = .send addr₁)
    (hnotRej₁ : ¬ RunRejected ev1)
    (hwrap₁ : runWrapped ev1 = true)
    (hQ_gt : ∀ u n, k < n → Q vis u n)
    (hQ_8 : ∀ u, Q vis u 8)
    (hQ_16 : ∀ u n, 16 ≤ n → Q vis u n)
    (hQ_32 : ∀ u, Q vis u 32)
    (hQ_m1 : ∀ idx : Nat,
      (⟨.pt, [randTerm idx 32], .single, none⟩ : VisEntry) ∈ vis →
      g.σ idx 32 = ev1.input →
      Q vis (randTerm idx 32) (g.σ idx 32).length)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis, MemoInjSubterm (Q vis) interp S g t := by
  obtain ⟨hcompat, hgwf, ⟨_, hreach₀, hswf, _⟩, hme⟩ := hex
  set tr₀ := setupTrace r
  obtain ⟨pre, s₀, ss₁, v₀, vs₁, hss_eq₀, hvis_eq₀, hpre_inv, hRun₀, hM₁⟩ :=
    matchesEventsAt_run_of_not_rejected hnotRej₀ hme
  obtain ⟨mid, s₁, post, v₁, vs₂, hss₁_eq, hvs₁_eq, hmid_inv, hRun₁, hM₂⟩ :=
    matchesEventsAt_run_of_not_rejected hnotRej₁ hM₁
  have ⟨hpost_inv, hvs₂_nil⟩ : (∀ x ∈ post, x.cls = .invisible) ∧ vs₂ = [] := by
    cases hM₂ with | nil hp => exact ⟨hp, rfl⟩
  subst hvs₂_nil
  rw [List.append_nil] at hvs₁_eq
  subst hvs₁_eq hss₁_eq hss_eq₀ hvis_eq₀
  set tr₁ := runSteps pre tr₀ with htr₁_def
  obtain ⟨hswf_pre, hs₀_pre, _, hswf_after₀⟩ :=
    stepsWF_split pre (s₀ :: mid ++ s₁ :: post) tr₀ hswf
  obtain ⟨_, _, hs₁_lok, _⟩ := stepsWF_split mid (s₁ :: post) (s₀.next tr₁) hswf_after₀
  have hreach₁ := reachable_of_stepsWF pre hreach₀ hswf_pre
  obtain ⟨a, idS, regB, hb, ikA, ikB, spk, pqpk, rfl, hnext₀, hv₀_not, hpqpk_len,
    hek_gt, hent_gt, hdhs_gt, ho_ikA, ho_ikB, ho_spk, ho_pqpk, hrk, hck, hpqr⟩ :=
    extract_ev0_aliceStart_gt hlaws hhooks hk hwf hcompat hgwf
      (fun _ h => List.mem_append_left _ h) hcmd₀ hno_opk hpre_inv hreach₁ hs₀_pre hRun₀
  set o := CompTrace.aliceOut tr₁ ikA ikB spk pqpk none
  have hof : ∀ {t}, MemoInjGt interp S g k t → MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g t :=
    memoInjSubterm_of_gt hQ_gt
  have ho_ct_q := hof (memoInjGt_kemEncap_fst_of_hooks hhooks (by omega) hpqpk_len ho_pqpk hent_gt)
  have ho_ek_q := hof (memoInjGt_dhPk_of_laws hlaws hk hek_gt)
  rw [hnext₀] at hs₁_lok hRun₁
  set tr₂ := runSteps mid (localAliceStartTr tr₁ a r.bob o) with htr₂_def
  obtain ⟨_, _, hfits₁, _, hok₁, _, hv₁_eq, _, _, _, hv₁_split, hinp₁, _⟩ := hRun₁
  rw [hcmd₁] at hfits₁
  cases hs₁_eq : s₁ with
  | messageEncryptAbort me₁ stIdx₁ =>
    rw [hs₁_eq] at hok₁
    have habort_eq : (Step.messageEncryptAbort me₁ stIdx₁).ok tr₂ =
        ((DY.Libsignal.TripleRatchet.messageEncryptAbort me₁ stIdx₁).run tr₂).1.isSome :=
      stepIn_ok DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me₁, stIdx₁) tr₂
    rw [habort_eq] at hok₁
    unfold DY.Libsignal.TripleRatchet.messageEncryptAbort at hok₁
    obtain ⟨_, _, h1, _⟩ := run_bind_isSome hok₁
    obtain ⟨_, _, h2, _⟩ := run_bind_isSome h1
    rw [DY.Traceful.run_failure] at h2; cases h2
  | messageEncrypt me₁ stIdx₁ cl₀ pqIdx₁ =>
    rw [hs₁_eq] at hok₁ hs₁_lok hv₁_eq
    obtain ⟨st₁, hst₁_at, hcl₀, hnext₁⟩ := messageEncrypt_ok_eq_localEncTr hok₁ hs₁_lok
    have hnoTR₁ : NoTRState tr₁ := fun n => by
      rw [htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv n]
      exact noTRState_setupTrace r n
    have hat_tr₂ : ∀ j, (tr₂.at? j : Option TRStEntry) =
        if j = tr₁.length + 8 then some (TRStE a (localAliceStartState tr₁ r.bob o))
        else none := fun j => by
      rw [htr₂_def, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv j,
        at?_trSt_localAliceStartTr_of_noTRState hnoTR₁ a r.bob o j]
    rw [hat_tr₂ stIdx₁] at hst₁_at
    split_ifs at hst₁_at with hstIdx₁_eq
    · simp only [Option.some.injEq] at hst₁_at
      cases hst₁_at
      set stA₀ := localAliceStartState tr₁ r.bob o
      set m₁ := randTerm tr₂.length 32
      set coins₁ := randTerm (tr₂.length + 1) cl₀
      set pqSalt₁ := (DY.Spqr.spqrSend stA₀.spqr coins₁).2.1
      dsimp only [stepView] at hv₁_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd hok₁ h), hnext₁,
        exposures_localEncTr, List.append_nil, newRandoms_localEncTr] at hv₁_eq
      have hm₁_mem : (⟨.pt, [m₁], .single, none⟩ : VisEntry) ∈ v₀ ++ vs₁ := by
        apply List.mem_append_right
        rw [hv₁_eq]
        exact List.mem_append_left _ List.mem_cons_self
      have hσ_m₁ : g.σ tr₂.length 32 = ev1.input := by
        have hv₁_head := hv₁_split.symm.trans hv₁_eq
        dsimp only [encDraws, List.cons_append] at hv₁_head
        injection hv₁_head with hinp₁_eq _
        have hkind₁ : inputKind ev1 = .pt := by simp [inputKind, hcmd₁]
        rw [hkind₁, hinp₁_eq] at hinp₁
        have hbm₁ := hinp₁.2
        dsimp only [List.map_cons, List.map_nil] at hbm₁
        change [(gamma' interp S g m₁).bytes] = [ev1.input] at hbm₁
        rw [gamma'_randTerm interp S g tr₂.length 32 (by decide)] at hbm₁
        injection hbm₁ with hhead
      have hm₁_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g m₁ :=
        memoInjSubterm_randTerm (.inr (hQ_m1 tr₂.length hm₁_mem hσ_m₁))
      have hcoins₁_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g coins₁ := by
        change MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g (randTerm (tr₂.length + 1) cl₀)
        rcases hcl₀ with rfl | hsz
        · exact memoInjSubterm_randTerm (.inl rfl)
        · have hcl_nz : cl₀ ≠ 0 := by rcases hsz with rfl | rfl <;> decide
          have hcl_bne : (cl₀ != 0) = true := by rcases hsz with rfl | rfl <;> decide
          have hm : rngEntry (randTerm (tr₂.length + 1) cl₀) ∈ v₀ ++ vs₁ :=
            List.mem_append_right _ (by
              rw [hv₁_eq]; exact List.mem_append_left _ (by simp [encDraws, rngEntry, hcl_bne]))
          have hlen := hgwf.1 _ hm rfl (tr₂.length + 1) cl₀ hcl_nz (by simp [rngEntry])
          exact memoInjSubterm_randTerm (.inr (hQ_gt _ _ (by omega)))
      have hcc := memoInjGt_createChain_of_laws hlaws hk hrk ho_spk hdhs_gt
      have hmyIk_q := hof (memoInjGt_serializedIk ho_ikA)
      have hpeerIk_q := hof (memoInjGt_serializedIk ho_ikB)
      have hrk_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g stA₀.rk := hof hcc.1
      have hdhs_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g stA₀.dhs := hof hdhs_gt
      have hdhs_pk_q := hof (memoInjGt_dhPk_of_laws hlaws hk hdhs_gt)
      have hcks_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g stA₀.cks := hof hcc.2
      have hsid_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g stA₀.sid :=
        hof (memoInjGt_concat (memoInjGt_dhPk_of_laws hlaws hk hdhs_gt) hrk)
      have hspqr₀_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g stA₀.spqr :=
        hof (memoInjGt_spqrInit hpqr (memoInjGt_lit interp S g k _))
      have hspqr₁ := memoInjSubterm_spqrSend hspqr₀_q hcoins₁_q
      have hck1_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g
          (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).1 :=
        memoInjSubterm_hmac hQ_32 hcks_q (memoInjSubterm_lit _ interp S g _)
      have hseed1_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g
          (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2 :=
        memoInjSubterm_hmac hQ_32 hcks_q (memoInjSubterm_lit _ interp S g _)
      have hstA₁_ser_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g
          (DY.Comparse.serialize (⟨a, localEncState stA₀ coins₁⟩ :
            DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)) :=
        memoInjSubterm_serialize_local_tr hmyIk_q hpeerIk_q hrk_q hdhs_q hck1_q hsid_q
          hspqr₁.1 fun d hd => by
            simp only [localEncState] at hd
            rcases List.mem_singleton.mp hd with rfl
            exact ⟨hof ho_spk, hof hck⟩
      have hmsg₁_q : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g
          (localEncMsg stA₀ coins₁ pqSalt₁ m₁) := by
        unfold localEncMsg
        dsimp only
        have hprk := memoInjSubterm_hmac hQ_32 hspqr₁.2.1 hseed1_q
        have hinfo : MemoInjSubterm (Q (v₀ ++ vs₁)) interp S g
            (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") :=
          memoInjSubterm_lit _ interp S g _
        have hck_len : (gamma interp S g
            (DY.Libsignal.TripleRatchet.hkdfBlock1
              (DY.Libsignal.TripleRatchet.hmac pqSalt₁
                (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2)
              (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys"))).length = 32 :=
          gamma_hmac_bytes_len interp S g _ _
        have hiv_len : 16 ≤ (gamma interp S g
            (DY.Libsignal.TripleRatchet.hkdfBlock3
              (DY.Libsignal.TripleRatchet.hmac pqSalt₁
                (DY.Libsignal.TripleRatchet.kdfCk stA₀.cks).2)
              (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys"))).length := by
          unfold DY.Libsignal.TripleRatchet.hkdfBlock3
          rw [gamma_hmac_bytes_len]; decide
        have hwire := memoInjSubterm_trHonestWireMsg (ns := stA₀.ns) (pn := stA₀.pn) hdhs_pk_q
          (memoInjSubterm_symEnc_of_hooks hhooks hQ_16 hck_len hiv_len
            (memoInjSubterm_hkdfBlock1 hQ_32 hprk hinfo)
            (memoInjSubterm_hkdfBlock3 hQ_32 hprk hinfo) hm₁_q)
          hspqr₁.2.2
        exact memoInjSubterm_concat hwire
          (memoInjSubterm_computeMac hQ_32 hQ_8
            (memoInjSubterm_hkdfBlock2 hQ_32 hprk hinfo) hmyIk_q hpeerIk_q hwire)
      have htr₄_eq : runTrace r (pre ++ Step.aliceStart a r.bob idS regB hb ::
          (mid ++ Step.messageEncrypt a stIdx₁ cl₀ pqIdx₁ :: post)) =
          runSteps post (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁) := by
        unfold runTrace; rw [runSteps_append_local]; dsimp only [runSteps]
        rw [← htr₁_def, hnext₀, runSteps_append_local]; dsimp only [runSteps]
        rw [← htr₂_def, hnext₁]
      rw [htr₄_eq]
      set tr₄ := runSteps post (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁) with htr₄_def
      intro t ht
      unfold prefixTerms principalTerms at ht
      rcases List.mem_append.mp ht with hprin | hpt
      · rcases List.mem_append.mp hprin with h12 | hsec
        · rcases List.mem_append.mp h12 with hsend | hst
          · obtain ⟨w, hw_f, ht_w⟩ := List.mem_flatMap.mp hsend
            obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
            have hw_k := beq_iff_eq.mp hw_k
            rcases List.mem_append.mp hw_v with hw₀ | hw₁
            · exact False.elim ((hv₀_not w hw₀).1 hw_k)
            · rw [hv₁_eq] at hw₁
              rcases List.mem_append.mp hw₁ with hw_dr | hw_se
              · dsimp only [encDraws] at hw_dr
                rcases List.mem_cons.mp hw_dr with rfl | hw_rng
                · cases hw_k
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw_rng; cases hw_k
              · unfold encSendEntry at hw_se
                rw [lastSent_localEncTr, hwrap₁] at hw_se
                dsimp only at hw_se
                rcases hpp : pendingPreKey tr₂ stIdx₁ with _ | ⟨ek_p, ct_p⟩ <;>
                  simp only [hpp] at hw_se
                · cases hw_se
                · rcases List.mem_singleton.mp hw_se with rfl
                  have ⟨hek_p, hct_p⟩ := pendingPreKey_tr2_memoInjSubterm hpre_inv hmid_inv
                    htr₁_def a o htr₂_def ho_ek_q ho_ct_q hpp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_w
                  rcases ht_w with rfl | rfl | rfl
                  · exact hek_p
                  · exact hct_p
                  · exact hmsg₁_q
          · obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst
            obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hls_mem
            unfold ExecTrace.getLocalStateAt at hj
            change ((tr₄.at? j : Option TRStEntry).map (·.st)) = some ls at hj
            rw [htr₄_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv j] at hj
            by_cases hj_lt : j < tr₂.length
            · have hat_lt : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? j :
                  Option TRStEntry) = (tr₂.at? j : Option TRStEntry) := by
                dsimp only [localEncTr]
                repeat rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _
                  (by simp only [length_append_entry]; omega)]
                exact Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hj_lt
              rw [hat_lt, hat_tr₂ j] at hj
              split_ifs at hj with hj8
              · simp only [Option.map_some, Option.some.injEq] at hj; subst hj
                exact hof (memoInjGt_localAliceStartState_of_laws tr₁ a r.bob o hlaws hk
                  ho_ikA ho_ikB ho_spk hrk hck hpqr hdhs_gt)
              · cases hj
            · by_cases hj5 : j = tr₂.length + 5
              · subst hj5
                have hat5 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at?
                    (tr₂.length + 5) : Option TRStEntry) =
                    some (TRStE a (localEncState stA₀ coins₁)) := by at?_localEncTr_tac
                rw [hat5] at hj
                simp only [Option.map_some, Option.some.injEq] at hj; subst hj
                exact hstA₁_ser_q
              · have hlen_enc : (localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).length =
                    tr₂.length + 7 := by
                  dsimp only [localEncTr]; simp only [length_append_entry]
                by_cases hj_ge7 : tr₂.length + 7 ≤ j
                · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by omega)] at hj; simp at hj
                · have hnone5 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? j :
                      Option TRStEntry) = none := by
                    rcases (show j = tr₂.length ∨ j = tr₂.length + 1 ∨ j = tr₂.length + 2 ∨
                        j = tr₂.length + 3 ∨ j = tr₂.length + 4 ∨ j = tr₂.length + 6 by
                          omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      at?_localEncTr_tac
                  rw [hnone5] at hj; simp at hj
        · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec
          unfold ExecTrace.getLocalStateAt at hi
          have hat_pq : (tr₄.at? i : Option PQXDHStEntry) = (tr₀.at? i : Option PQXDHStEntry) := by
            rw [htr₄_def, at?_runSteps_invisible (fun _ => rfl) _ hpost_inv i]
            have h1 : ((localEncTr tr₂ a stIdx₁ cl₀ stA₀ pqSalt₁).at? i :
                Option PQXDHStEntry) = (tr₂.at? i : Option PQXDHStEntry) := by
              dsimp only [localEncTr]; repeat rw [at?_append_other_eq _ _ rfl]
            rw [h1, htr₂_def, at?_runSteps_invisible (fun _ => rfl) _ hmid_inv i,
              at?_pqSt_localAliceStartTr tr₁ a r.bob o i,
              htr₁_def, at?_runSteps_invisible (fun _ => rfl) tr₀ hpre_inv i]
          change (((tr₄.at? i : Option PQXDHStEntry).map (·.st)).map DY.Comparse.serialize) =
            some t at hi
          rw [hat_pq] at hi
          rcases hat₀ : (tr₀.at? i : Option PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
          · simp [hat₀] at hi
          · simp only [hat₀, Option.map_some, Option.some.injEq] at hi; subst hi
            exact hof (setup_pqSt_memoInjGt hk hwf hcompat hreach₀ hat₀)
      · obtain ⟨w, hw_f, ht_w⟩ := List.mem_flatMap.mp hpt
        obtain ⟨hw_v, hw_k⟩ := List.mem_filter.mp hw_f
        have hw_k := beq_iff_eq.mp hw_k
        rcases List.mem_append.mp hw_v with hw₀ | hw₁
        · exact False.elim ((hv₀_not w hw₀).2 hw_k)
        · rw [hv₁_eq] at hw₁
          rcases List.mem_append.mp hw₁ with hw_dr | hw_se
          · dsimp only [encDraws] at hw_dr
            rcases List.mem_cons.mp hw_dr with rfl | hw_rng
            · rcases List.mem_singleton.mp ht_w with rfl; exact hm₁_q
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw_rng; cases hw_k
          · unfold encSendEntry at hw_se
            rw [lastSent_localEncTr, hwrap₁] at hw_se
            dsimp only at hw_se
            rcases hpp : pendingPreKey tr₂ stIdx₁ with _ | ⟨_, _⟩ <;>
              simp only [hpp] at hw_se
            · cases hw_se
            · rcases List.mem_singleton.mp hw_se with rfl; cases hw_k
  | _ => rw [hs₁_eq] at hfits₁; cases hfits₁

theorem not_nextEventCollides_send_of_memoLen_excl
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs : List CliEvent}
    {ev : RunEvent} {addr : CryptoVerification.SignalSession.Address} {len : Nat}
    (hcmd : ev.cmd = .send addr)
    (hlen : ev.input.length = len)
    (hex : Explains interp r S g ss vis evs)
    (hpfx : ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      ∀ x ∈ (gamma' interp S g t).memo,
        assumedInjective x.1 = true → x.1 ∉ plaintextTerms vis → x.2.2.length ≠ len) :
    ¬ NextEventCollides interp r S g ss vis evs ev := by
  intro hcol
  unfold NextEventCollides at hcol
  rw [hcmd] at hcol
  dsimp only at hcol
  set tr := runTrace r ss
  have hrand := gamma'_randTerm interp S g tr.length 32 (by decide)
  have hσ : g.σ tr.length 32 = ev.input := by
    have hbme := hcol.1.2
    dsimp only [ptEntryAt, List.map_cons, List.map_nil] at hbme
    change [(gamma' interp S g (randTerm tr.length 32)).bytes] = [ev.input] at hbme
    rw [hrand] at hbme
    injection hbme with hhead _
  obtain ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩ := hcol.2 g ⟨rfl, vis, hex⟩
  simp only [ptEntryAt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    hrand, List.mem_singleton] at hx₁
  subst hx₁
  obtain ⟨hx₂_not_pts, hinj₂, _⟩ :=
    hpts₁ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  have hx₂_not_excl : x₂.1 ∉ plaintextTerms vis :=
    fun hm => hx₂_not_pts (List.mem_append_left _ hm)
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    exact hpfx t ht_mem x₂ hx₂_mem hinj₂ hx₂_not_excl (by rw [← hbytes_eq, hσ, hlen])
  · simp only [ptEntryAt, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hrand, List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

end

end Symbolic.BugInjection.Proofs.Common.SendStepShared
