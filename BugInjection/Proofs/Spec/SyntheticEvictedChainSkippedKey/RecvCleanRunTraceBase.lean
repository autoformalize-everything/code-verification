/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeTrace
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Tests.Nonvacuity
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network

/-!
# Clean Schedule Trace Primitives and Initial Handshake Steps

Re-exports shared trace primitives from `CleanTraceKit`, defines the `AllRecvChainsHonest`
invariant, and proves symbolic execution of Calls `0..3` (`aliceStart`, Alice's two initial sends,
and `bobStart`) on `cleanCallSteps cls cleanSpqrIdxs`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase

open DY (Bytes ExecTrace Participant Trace Traceful ExecTraceTypes TraceEntryHas)
open DY.Bytes (view?)
open DY.BytesView (pack)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Spqr (spqrInit spqrSend spqrRecv)
open DY.Libsignal.PQXDH (PreKeyMsgHandles)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain SessionInfo kdfCk createChain setRecvChain
   isCurrentSnapshot maxReceiverChains spqrA2B spqrB2A u32Max)
open DY.Libsignal.Composed (reachability)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step stepIn setupTrace setupRandoms)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs bobSt0 bobAgreement_honest encSt encMsg encSig parse_encMsg
   ratchetState recvSt recvKey mac_ok dec_ok rnd createChain_comm
   registerIdentityTr genSignedPrekeyTr genPQPrekeyTr
   aliceTr aliceTrOpt skipTr StP StT RndE NetE EvP EvT EvC)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB dhsA o1 keys1 stA0 bh1 kh1
   t1 t2 t3 t4 t5 t1_length t2_length t3_length t4_length t5_length t5_runs t5_stA0_at)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedI0 evictedHooks0 evictedCompFitsPinned)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup
  (r0 r_alice_eq r_bob_eq)

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at at?_append_self_proj at?_append_of_lt
   runs_cast stepIn_next stepIn_isSome encTrGen encTrGen_length encTrGen_le
   x25519LowOrder_dhPk isCanonicalKey_dhPk bytesToLiteral_spqrSendMsg skipTr_zero skipTr_one
   isCurrentSnapshot_self isCurrentSnapshot_non aliceTrOpt_le)

theorem Runs.messageEncryptGen {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1)).at? pqH = some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH) tr (tr.length + 6)
      (encTrGen tr me stH cl st pq) :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.Runs.messageEncryptGen hst hns hpq

theorem isCurrentSnapshot_ne {tr : ExecTrace} {me me' : Participant}
    {st st' : TRState} {k : Nat}
    (hst : tr.at? k = some (StT me st)) (hne : (me' != me) = true)
    (hcur : isCurrentSnapshot tr k = true) :
    isCurrentSnapshot (tr.append (StT me' st')) k = true :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.isCurrentSnapshot_st_ne hst hne hcur

/-- Canonical SPQR message header indices for `cleanCallSteps` (`2` at `bobStart`, `1` on whispers). -/
def cleanSpqrIdxs (k : Nat) : UInt32 :=
  if k = 3 then 2 else 1

/-- All timestamps `ts` whose `dhPk (rnd ts 32)` can appear as a `RecvChain.ratchetKey` in `ssClean`. -/
def ratchetKeyTimestamps : List Nat :=
  [10, 24, 45, 62, 76, 90, 104, 118, 132, 146, 160, 174, 188]

theorem setupTrace_r0_eq : setupTrace r0 = t4 :=
  Symbolic.Proofs.Tests.Nonvacuity.keySetupTrace_eq

theorem setupTrace_eq_t4 {r : ProtocolSetup}
    (hfit : evictedCompFitsPinned (evictedI0, evictedHooks0) r) :
    setupTrace r = t4 := by
  unfold setupTrace
  rw [r_alice_eq hfit, r_bob_eq hfit, show r.withOpk = r0.withOpk from hfit.1.1.2.1]
  exact setupTrace_r0_eq

theorem setupRandoms_len_eq {r : ProtocolSetup}
    (hfit : evictedCompFitsPinned (evictedI0, evictedHooks0) r) :
    (setupRandoms r).length = (if r.withOpk then 7 else 6) := by
  have ho : r.withOpk = false := hfit.1.1.2.1
  unfold setupRandoms
  rw [setupTrace_eq_t4 hfit, ← setupTrace_r0_eq, ho]
  exact Symbolic.Swarm.CREF.TR.setupRandoms_length r0 (by decide)

/-- Every stored `TRState` on `tr` only holds receiver chains with `ratchetKey = dhPk (rnd ts 32)`
for `ts ∈ ratchetKeyTimestamps`. -/
def AllRecvChainsHonest (tr : ExecTrace) : Prop :=
  ∀ (idx : Nat) (me : Participant) (st : TRState),
    tr.at? idx = some (StT me st) →
    ∀ c ∈ st.recv, ∃ ts ∈ ratchetKeyTimestamps, c.ratchetKey = dhPk (rnd ts 32)

theorem allRecvChainsHonest_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none)
    (h : AllRecvChainsHonest tr) :
    AllRecvChainsHonest (tr.append e) := by
  intro idx me st hat
  by_cases hlt : idx < tr.length
  · rw [at?_append_of_lt tr e hlt] at hat; exact h idx me st hat
  · by_cases heq : idx = tr.length
    · subst heq; rw [at?_append_self_proj, hnone] at hat; cases hat
    · have hge : (tr.append e).length ≤ idx := by rw [append_len]; omega
      have hlt' := Trace.at?_eq_some_implies_length_le
        (EntryT := DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState)) (tr.append e) idx
      rw [hat] at hlt'; simp at hlt'; omega

theorem allRecvChainsHonest_append_st {tr : ExecTrace} {me : Participant} {st : TRState}
    (h : AllRecvChainsHonest tr)
    (hst : ∀ c ∈ st.recv, ∃ ts ∈ ratchetKeyTimestamps, c.ratchetKey = dhPk (rnd ts 32)) :
    AllRecvChainsHonest (tr.append (StT me st)) := by
  intro idx me' st' hat
  by_cases hlt : idx < tr.length
  · rw [at?_append_of_lt tr (StT me st) hlt] at hat; exact h idx me' st' hat
  · by_cases heq : idx = tr.length
    · subst heq; rw [Trace.at?_append] at hat
      have h1 : StT me st = StT me' st' := Option.some.inj hat; cases h1; exact hst
    · have hge : (tr.append (StT me st)).length ≤ idx := by rw [append_len]; omega
      have hlt' := Trace.at?_eq_some_implies_length_le
        (EntryT := DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState)) (tr.append (StT me st)) idx
      rw [hat] at hlt'; simp at hlt'; omega

theorem allRecvChainsHonest_of_le {t1 t2 : ExecTrace} (hle : t1 ≤ t2)
    (h : AllRecvChainsHonest t2) : AllRecvChainsHonest t1 :=
  fun idx me st hat => h idx me st (at?_mono hle hat)

def pt1Clean : Bytes := rnd 31 32
def coins1Clean (cls : Nat → Nat) : Bytes := rnd 32 (cls 0)
def key1Clean (cls : Nat → Nat) : Bytes := (spqrSend stA0.spqr (coins1Clean cls)).2.1
def stA1Clean (cls : Nat → Nat) : TRState := encSt stA0 (coins1Clean cls)
def m1Clean (cls : Nat → Nat) : Bytes := encMsg stA0 (coins1Clean cls) (key1Clean cls) pt1Clean
def trClean2 (cls : Nat → Nat) : ExecTrace :=
  encTrGen t5 "alice" 30 (cls 0) stA0 (key1Clean cls)

theorem trClean2_length (cls : Nat → Nat) : (trClean2 cls).length = 38 := by
  rw [trClean2, encTrGen_length, t5_length]

def pt2Clean : Bytes := rnd 38 32
def coins2Clean (cls : Nat → Nat) : Bytes := rnd 39 (cls 1)
def key2Clean (cls : Nat → Nat) : Bytes := (spqrSend (stA1Clean cls).spqr (coins2Clean cls)).2.1
def pqm2Clean (cls : Nat → Nat) : Bytes := (spqrSend (stA1Clean cls).spqr (coins2Clean cls)).2.2
def stA2Clean (cls : Nat → Nat) : TRState := encSt (stA1Clean cls) (coins2Clean cls)
def m2Clean (cls : Nat → Nat) : Bytes :=
  encMsg (stA1Clean cls) (coins2Clean cls) (key2Clean cls) pt2Clean
def trClean3 (cls : Nat → Nat) : ExecTrace :=
  encTrGen (trClean2 cls) "alice" 36 (cls 1) (stA1Clean cls) (key2Clean cls)

theorem trClean3_length (cls : Nat → Nat) : (trClean3 cls).length = 45 := by
  rw [trClean3, encTrGen_length, trClean2_length]

def mhClean3 : PreKeyMsgHandles := { ek := 25, ct := 26, msg := 44 }
def dhsB0Clean : Bytes := rnd 45 32
def stB00Clean (cls : Nat → Nat) : TRState :=
  bobSt0 "alice" ikB spkB (dhPk ikA) keys1
    (encSig (stA1Clean cls) (coins2Clean cls) (key2Clean cls) pt2Clean)
def stB0'Clean (cls : Nat → Nat) : TRState :=
  (ratchetState (stB00Clean cls) (dhPk dhsA) dhsB0Clean).1
def cB0Clean (cls : Nat → Nat) : RecvChain :=
  (ratchetState (stB00Clean cls) (dhPk dhsA) dhsB0Clean).2
def cB0'Clean (cls : Nat → Nat) : RecvChain :=
  { cB0Clean cls with chainKey := (kdfCk (kdfCk (cB0Clean cls).chainKey).1).1, index := 2 }
def seedB0Clean (cls : Nat → Nat) : Bytes :=
  (kdfCk (kdfCk (cB0Clean cls).chainKey).1).2
def stB3Clean (cls : Nat → Nat) : TRState :=
  { stB0'Clean cls with
    recv := [cB0'Clean cls]
    spqr := recvSt (stB0'Clean cls).spqr (pqm2Clean cls) }

def bobStartSpqrKey0 : Bytes :=
  DY.Spqr.spqrChainKey keys1.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 2)

/-- Symbolic trace after Call 3 (`bobStart`), which logs the skipped chain key at index 0 and stores
Bob's initial `TRState`. -/
def trClean4 (cls : Nat → Nat) : ExecTrace :=
  let tr1 := ((trClean3 cls).append (RndE 32)).append (NetE bobStartSpqrKey0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB0Clean)))).append
      (EvT (.HonestDH ((stB0'Clean cls).sessionInfo "bob") dhsB0Clean 0))).append
      (EvC (.HandshakeSession ((stB0'Clean cls).sessionInfo "bob") 47))
  let trS := tr5.append
    (EvT (.SkippedKeyStored ((stB0'Clean cls).sessionInfo "bob") (dhPk dhsA) 0
      (kdfCk (cB0Clean cls).chainKey).2 2 54))
  ((trS.append (EvT (.Received "bob" "alice" (dhPk dhsA) 1 pt2Clean))).append
    (EvT (.MessageKey ((stB0'Clean cls).sessionInfo "bob") .receiver
      (seedB0Clean cls) (key2Clean cls) 1 2 54))).append
    (StT "bob" (stB3Clean cls))

theorem trClean4_length (cls : Nat → Nat) : (trClean4 cls).length = 55 := by
  dsimp only [trClean4]; simp only [append_len, trClean3_length]

theorem t4_entry_facts :
    t4.at? 1 = some (EvP (.IdentityRegistered "alice" (dhPk ikA) (DY.Signature.vk ikA) true)) ∧
    t4.at? 9 = some (StP "bob" { kind := .identity, sk := ikB }) ∧
    t4.at? 13 = some (StP "bob" { kind := .signedPrekey, sk := spkB }) ∧
    t4.at? 19 = some (StP "bob" { kind := .pqPrekey, sk := pqskB }) ∧
    AllRecvChainsHonest t4 := by
  obtain ⟨ht1, ht2, ht3, ht4, ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ :=
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.t4_entry_facts
  have hhon_nil : AllRecvChainsHonest Trace.nil := fun i _ _ h => by
    have hlt := Trace.at?_eq_some_implies_length_le
      (EntryT := DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState)) (Trace.nil : ExecTrace) i
    rw [h, DY.Trace.length_eq_1] at hlt; simp at hlt
  have hhon4 : AllRecvChainsHonest t4 := by
    rw [ht4]; dsimp only [genPQPrekeyTr]; iterate 6 refine allRecvChainsHonest_append_non _ rfl ?_
    rw [ht3]; dsimp only [genSignedPrekeyTr]; iterate 6 refine allRecvChainsHonest_append_non _ rfl ?_
    rw [ht2]; dsimp only [registerIdentityTr]; iterate 5 refine allRecvChainsHonest_append_non _ rfl ?_
    rw [ht1]; dsimp only [registerIdentityTr]; iterate 5 refine allRecvChainsHonest_append_non _ rfl ?_
    exact hhon_nil
  exact ⟨ha1, hb9, hs13, hp19, hhon4⟩

theorem s0_next_ok :
    (Step.aliceStart "alice" "bob" 4 6 bh1).next t4 = t5 ∧
    (Step.aliceStart "alice" "bob" 4 6 bh1).ok t4 = true :=
  ⟨(stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ t4).trans t5_runs.2,
   (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ t4).trans
     (congrArg Option.isSome t5_runs.1)⟩

theorem s1_next_ok (cls : Nat → Nat) :
    (Step.messageEncrypt "alice" 30 (cls 0) 33).next t5 = trClean2 cls ∧
    (Step.messageEncrypt "alice" 30 (cls 0) 33).ok t5 = true := by
  have hpq : (((t5.append (RndE 32)).append (RndE (cls 0))).append
      (NetE (spqrSend stA0.spqr (rnd (t5.length + 1) (cls 0))).2.1)).at? 33 =
      some (NetE (key1Clean cls)) := by
    rw [show rnd (t5.length + 1) (cls 0) = coins1Clean cls by rw [t5_length]; rfl]
    exact at?_append_at _ (NetE (key1Clean cls)) (by simp only [append_len, t5_length])
  have hr := runs_cast (Runs.messageEncryptGen (tr := t5) (stH := 30) (cl := cls 0) (pqH := 33)
    (st := stA0) (pq := key1Clean cls) t5_stA0_at (by decide) hpq) (by rw [t5_length]) rfl
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5).trans
      (congrArg Option.isSome hr.1)⟩

theorem s2_next_ok (cls : Nat → Nat) :
    (Step.messageEncrypt "alice" 36 (cls 1) 40).next (trClean2 cls) = trClean3 cls ∧
    (Step.messageEncrypt "alice" 36 (cls 1) 40).ok (trClean2 cls) = true := by
  have hst : (trClean2 cls).at? 36 = some (StT "alice" (stA1Clean cls)) := by
    dsimp only [trClean2, encTrGen, stA1Clean]
    rw [show rnd (t5.length + 1) (cls 0) = coins1Clean cls by rw [t5_length]; rfl]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t5_length]))
  have hpq : ((((trClean2 cls).append (RndE 32)).append (RndE (cls 1))).append
      (NetE (spqrSend (stA1Clean cls).spqr (rnd ((trClean2 cls).length + 1) (cls 1))).2.1)).at?
      40 = some (NetE (key2Clean cls)) := by
    rw [show rnd ((trClean2 cls).length + 1) (cls 1) = coins2Clean cls by rw [trClean2_length]; rfl]
    exact at?_append_at _ (NetE (key2Clean cls)) (by simp only [append_len, trClean2_length])
  have hns : (stA1Clean cls).ns ≠ u32Max := by
    dsimp only [stA1Clean, encSt, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]; decide
  have hr := runs_cast (Runs.messageEncryptGen (tr := trClean2 cls) (stH := 36) (cl := cls 1)
    (pqH := 40) (st := stA1Clean cls) (pq := key2Clean cls) hst hns hpq)
    (by rw [trClean2_length]) rfl
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem s3_next_ok (cls : Nat → Nat) :
    (Step.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)).next (trClean3 cls) =
      trClean4 cls ∧
    (Step.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)).ok (trClean3 cls) = true := by
  change (Step.bobStart "bob" "alice" kh1 1 mhClean3 40 2).next (trClean3 cls) = trClean4 cls ∧
    (Step.bobStart "bob" "alice" kh1 1 mhClean3 40 2).ok (trClean3 cls) = true
  obtain ⟨ha1, hb9, hs13, hp19, _⟩ := t4_entry_facts
  have h53 : t5 ≤ trClean3 cls :=
    Trace.le_trans _ _ _ (encTrGen_le _ _ _ _ _ _) (encTrGen_le _ _ _ _ _ _)
  have h43 : t4 ≤ trClean3 cls := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h53
  have hek : (trClean3 cls).at? 25 = some (NetE o1.ek) := by
    refine at?_mono h53 ?_; dsimp only [t5, aliceTr, aliceTrOpt, o1,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt]
    rw [t4_length]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hct : (trClean3 cls).at? 26 = some (NetE o1.ct) := by
    refine at?_mono h53 ?_; dsimp only [t5, aliceTr, aliceTrOpt, o1,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt]
    rw [t4_length]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hmsg : (trClean3 cls).at? 44 = some (NetE (m2Clean cls)) := by
    dsimp only [trClean3, encTrGen, m2Clean]
    rw [show rnd (trClean2 cls).length 32 = pt2Clean by rw [trClean2_length]; rfl,
        show rnd ((trClean2 cls).length + 1) (cls 1) = coins2Clean cls by rw [trClean2_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
  have hpq : (((trClean3 cls).append (RndE 32)).append (NetE bobStartSpqrKey0)).at? 40 =
      some (NetE (key2Clean cls)) := by
    refine at?_mono (le_append_of_le (Trace.append_le _ _) _) ?_
    dsimp only [trClean3, encTrGen]
    rw [show rnd ((trClean2 cls).length + 1) (cls 1) = coins2Clean cls by rw [trClean2_length]; rfl]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ (NetE (key2Clean cls)) (by simp only [append_len, trClean2_length]))
  have hrecv : spqrRecv (stB0'Clean cls).spqr (pqm2Clean cls) 2 =
      some ((stB3Clean cls).spqr, bobStartSpqrKey0) := by
    unfold spqrRecv DY.Spqr.spqrEmptyMsg pqm2Clean; rw [bytesToLiteral_spqrSendMsg]
    have hinit : (stB0'Clean cls).spqr.view? DY.Spqr.InitState.SubF =
        some { authKey := keys1.pqr, params := spqrB2A } := by
      dsimp only [stB0'Clean, ratchetState, stB00Clean, bobSt0, spqrInit]
      exact DY.BytesView.view_pack _
    rw [hinit]; dsimp only; rw [DY.Spqr.spqrParamsDir?_spqrParams .b2a]; rfl
  have hseed : (kdfCk (stA1Clean cls).cks).2 = seedB0Clean cls := by
    show (kdfCk (kdfCk (createChain keys1.rk (dhPk spkB) dhsA).2).1).2 =
      (kdfCk (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).1).2
    rw [createChain_comm keys1.rk dhsA spkB]
  have hset : setRecvChain (stB0'Clean cls).recv (cB0'Clean cls) = [cB0'Clean cls] := by
    simp [setRecvChain, stB0'Clean, ratchetState, cB0'Clean, cB0Clean, stB00Clean, bobSt0,
      maxReceiverChains]
  have hrs : ratchetState (bobSt0 "alice" ikB spkB (dhPk ikA) keys1
      (encSig (stA1Clean cls) (coins2Clean cls) (key2Clean cls) pt2Clean))
      (encSig (stA1Clean cls) (coins2Clean cls) (key2Clean cls) pt2Clean).ratchetKey
      (rnd (trClean3 cls).length 32) = (stB0'Clean cls, cB0Clean cls) := by
    rw [trClean3_length]; rfl
  obtain ⟨hr1, hr2⟩ := Runs.bobStart (kh := kh1) (mh := mhClean3) (keys := keys1)
    (msg := encSig (stA1Clean cls) (coins2Clean cls) (key2Clean cls) pt2Clean) (t := m2Clean cls)
    (st' := stB0'Clean cls) (c := cB0Clean cls) (c' := cB0'Clean cls) (seed := seedB0Clean cls)
    (pq := key2Clean cls) (m := pt2Clean)
    (at?_mono h43 hb9) (at?_mono h43 hs13) (at?_mono h43 hp19) rfl (at?_mono h43 ha1) hek hct
    (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) hrs rfl hrecv hpq
    (mac_ok hseed rfl rfl) (dec_ok hseed) (stOut := stB3Clean cls) (by rw [hset]; rfl)
  have h01 : (0 : UInt32) + 1 = 1 := rfl
  have hskip : ∀ tr5 src,
      skipTr tr5 ((stB0'Clean cls).sessionInfo "bob") (dhPk dhsA) (cB0Clean cls) src 1 =
        tr5.append (EvT (.SkippedKeyStored ((stB0'Clean cls).sessionInfo "bob") (dhPk dhsA) 0
          (kdfCk (cB0Clean cls).chainKey).2 2 src)) :=
    fun tr5 src => skipTr_one tr5 _ _ (cB0Clean cls) src 1 rfl
  have hr : Runs (DY.Libsignal.Composed.bobStart "bob" "alice" kh1 1 mhClean3 40 2)
      (trClean3 cls) 54 (trClean4 cls) := by
    refine ⟨?_, ?_⟩
    · dsimp only [encSig, stA1Clean, encSt, stA0,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpt] at hr1
      rw [h01, hskip] at hr1; convert hr1 using 2; simp only [append_len, trClean3_length]
    · dsimp only [encSig, stA1Clean, encSt, stA0,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpt] at hr2
      rw [h01, hskip] at hr2; convert hr2 using 1
      dsimp only [trClean4]; simp only [append_len, trClean3_length]; rfl
  exact ⟨(stepIn_next DY.Libsignal.Composed.bobStart.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.Composed.bobStart.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
