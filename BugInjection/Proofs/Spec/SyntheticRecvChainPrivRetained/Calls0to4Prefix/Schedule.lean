/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Tests.Nonvacuity
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.UA.BI.Step
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network

/-!
# Clean 5-Step Symbolic Schedule & Front-to-Back Peeling (`Calls0to4Prefix/Schedule.lean`)

Provides:
1. The 5-step clean symbolic schedule (`cleanCallSteps cls`, `ssClean cls k`, `trClean1..trClean5`,
   `s0_next_ok..s4_next_ok`, `stepsWF_cleanCallSteps`), delegating shared trace primitives to
   `CleanTraceKit`.
2. Front-to-back `MatchesEventsAt` peeling helpers (`PeeledCall`, `evsRange`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open scoped DY.Libsignal.Composed
open DY (Bytes ExecTrace Participant Trace Traceful ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Spqr (spqrInit spqrSend spqrRecv)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain SessionInfo findRecvChain kdfCk createChain setRecvChain
   isCurrentSnapshot maxReceiverChains spqrB2A u32Max)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup Step VisEntry runSteps StepsWF StepsStateFaithful stepIn)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs bobSt0 bobAgreement_honest encSt encMsg encSig parse_encMsg
   ratchetState recvSt recvKey mac_ok dec_ok rnd createChain_comm
   aliceTr aliceTrOpt skipTr dhPk_rnd_ne StT RndE NetE EvP EvT EvC)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB dhsA o1 keys1 stA0 bh1 kh1 mh1
   t4 t5 t4_length t5_length t5_runs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (rcprTrace)

attribute [local irreducible] ev

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at at?_append_self_proj at?_append_of_lt
   stepIn_next stepIn_isSome encTrGen encTrGen_length encTrGen_le
   x25519LowOrder_dhPk isCanonicalKey_dhPk bytesToLiteral_spqrSendMsg spqrSend_st_not_init
   isCurrentSnapshot_self isCurrentSnapshot_non isCurrentSnapshot_st_ne)

private abbrev runs_cast := @Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.runs_cast
private abbrev skipTr_zero := @Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.skipTr_zero

theorem Runs.messageEncryptGen {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1)).at? pqH = some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH) tr (tr.length + 6)
      (encTrGen tr me stH cl st pq) :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.Runs.messageEncryptGen hst hns hpq

/-! ## 1. Clean 5-Step Symbolic Schedule (`Calls 0..4`) -/

/-- Valid SPQR coin draw lengths for the 2 `.send` steps (`s = 0, 1`). -/
def ValidCoinLens (cls : Nat → Nat) : Prop :=
  ∀ s < 2, cls s = 0 ∨ cls s = 32 ∨ cls s = 64

abbrev trClean1 : ExecTrace := t5

abbrev pt0Clean : Bytes := rnd 31 32
abbrev coins0Clean (cls : Nat → Nat) : Bytes := rnd 32 (cls 0)
def key0Clean (cls : Nat → Nat) : Bytes := (spqrSend stA0.spqr (coins0Clean cls)).2.1
def pqm0Clean (cls : Nat → Nat) : Bytes := (spqrSend stA0.spqr (coins0Clean cls)).2.2
def stA1Clean (cls : Nat → Nat) : TRState := encSt stA0 (coins0Clean cls)
def m0Clean (cls : Nat → Nat) : Bytes := encMsg stA0 (coins0Clean cls) (key0Clean cls) pt0Clean
def trClean2 (cls : Nat → Nat) : ExecTrace := encTrGen t5 "alice" 30 (cls 0) stA0 (key0Clean cls)

theorem trClean2_length (cls : Nat → Nat) : (trClean2 cls).length = 38 := by
  rw [trClean2, encTrGen_length, t5_length]

abbrev dhsB1Clean : Bytes := rnd 38 32
def stB20Clean (cls : Nat → Nat) : TRState :=
  bobSt0 "alice" ikB spkB (dhPk ikA) keys1 (encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean)
def stB20'Clean (cls : Nat → Nat) : TRState :=
  (ratchetState (stB20Clean cls) (dhPk dhsA) dhsB1Clean).1
def cBClean : RecvChain :=
  { ratchetKey := dhPk dhsA, chainKey := (createChain keys1.rk (dhPk dhsA) spkB).2,
    index := 0, rIdx := 2 }
def cB'Clean : RecvChain := { cBClean with chainKey := (kdfCk cBClean.chainKey).1, index := 1 }
def seedB0Clean : Bytes := (kdfCk cBClean.chainKey).2
def stB2Clean (cls : Nat → Nat) : TRState :=
  { stB20'Clean cls with
      recv := [cB'Clean]
      spqr := recvSt (spqrInit keys1.pqr spqrB2A) (pqm0Clean cls) }

def trClean3 (cls : Nat → Nat) : ExecTrace :=
  let tr1 := ((trClean2 cls).append (RndE 32)).append (NetE (key0Clean cls))
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB1Clean)))).append
      (EvT (.HonestDH ((stB20'Clean cls).sessionInfo "bob") dhsB1Clean 0))).append
      (EvC (.HandshakeSession ((stB20'Clean cls).sessionInfo "bob") 40))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 pt0Clean))).append
    (EvT (.MessageKey ((stB20'Clean cls).sessionInfo "bob") .receiver seedB0Clean (key0Clean cls)
      0 2 46))).append
    (StT "bob" (stB2Clean cls))

theorem trClean3_length (cls : Nat → Nat) : (trClean3 cls).length = 47 := by
  dsimp only [trClean3]; simp only [append_len, trClean2_length]

abbrev pt1Clean : Bytes := rnd 47 32
abbrev coins1Clean (cls : Nat → Nat) : Bytes := rnd 48 (cls 1)
def key1Clean (cls : Nat → Nat) : Bytes := (spqrSend (stB2Clean cls).spqr (coins1Clean cls)).2.1
def pqm1Clean (cls : Nat → Nat) : Bytes := (spqrSend (stB2Clean cls).spqr (coins1Clean cls)).2.2
def stB3Clean (cls : Nat → Nat) : TRState := encSt (stB2Clean cls) (coins1Clean cls)
def m1Clean (cls : Nat → Nat) : Bytes :=
  encMsg (stB2Clean cls) (coins1Clean cls) (key1Clean cls) pt1Clean
def trClean4 (cls : Nat → Nat) : ExecTrace :=
  encTrGen (trClean3 cls) "bob" 46 (cls 1) (stB2Clean cls) (key1Clean cls)

theorem trClean4_length (cls : Nat → Nat) : (trClean4 cls).length = 54 := by
  rw [trClean4, encTrGen_length, trClean3_length]

abbrev dhsA1Clean : Bytes := rnd 54 32
def stA3'Clean (cls : Nat → Nat) : TRState :=
  (ratchetState (stA1Clean cls) (dhPk dhsB1Clean) dhsA1Clean).1
def cA0Clean : RecvChain :=
  { ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }
def cA1RawClean : RecvChain :=
  { ratchetKey := dhPk dhsB1Clean, chainKey := (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2,
    index := 0, rIdx := 3 }
def cA1Clean : RecvChain :=
  { cA1RawClean with chainKey := (kdfCk cA1RawClean.chainKey).1, index := 1 }
def seedA1Clean : Bytes := (kdfCk cA1RawClean.chainKey).2
def stA4Clean (cls : Nat → Nat) : TRState :=
  { stA3'Clean cls with
      recv := [cA0Clean, cA1Clean]
      spqr := recvSt (stA1Clean cls).spqr (pqm1Clean cls) }

def trClean5 (cls : Nat → Nat) : ExecTrace :=
  let tr1 := ((((trClean4 cls).append (RndE 32)).append
      (NetE (recvKey (stA1Clean cls).spqr (pqm1Clean cls)))).append
      (EvT (.DHRatchet "alice" "bob" (dhPk dhsB1Clean) (dhPk dhsA1Clean)))).append
      (EvT (.HonestDH ((stA3'Clean cls).sessionInfo "alice") dhsA1Clean 1))
  ((tr1.append (EvT (.Received "alice" "bob" (dhPk dhsB1Clean) 0 pt1Clean))).append
    (EvT (.MessageKey ((stA3'Clean cls).sessionInfo "alice") .receiver seedA1Clean (key1Clean cls)
      0 3 36))).append
    (StT "alice" (stA4Clean cls))

theorem trClean5_length (cls : Nat → Nat) : (trClean5 cls).length = 61 := by
  dsimp only [trClean5]; simp only [append_len, trClean4_length]

def s0Clean : Step := .aliceStart "alice" "bob" 4 6 bh1
def s1Clean (cls : Nat → Nat) : Step := .messageEncrypt "alice" 30 (cls 0) 33
def s2Clean : Step := .bobStart "bob" "alice" kh1 1 mh1 33 1
def s3Clean (cls : Nat → Nat) : Step := .messageEncrypt "bob" 46 (cls 1) 49
def s4Clean : Step := .messageDecrypt "alice" 36 53 49 1

def cleanCallSteps (cls : Nat → Nat) : List Step :=
  [s0Clean, s1Clean cls, s2Clean, s3Clean cls, s4Clean]

theorem cleanCallSteps_length (cls : Nat → Nat) : (cleanCallSteps cls).length = 5 := rfl

def ssClean (cls : Nat → Nat) (k : Nat) : List Step :=
  (cleanCallSteps cls).take k

theorem ssClean_succ (cls : Nat → Nat) {k : Nat} (hk : k < 5) :
    ∃ s, (cleanCallSteps cls)[k]? = some s ∧ ssClean cls (k + 1) = ssClean cls k ++ [s] := by
  match k with
  | 0 | 1 | 2 | 3 | 4 => exact ⟨_, rfl, rfl⟩
  | n + 5 => omega

/-! ### Clean Symbolic Step Execution (`s0_next_ok .. s4_next_ok`) -/

private theorem trClean2_le_trClean3 (cls : Nat → Nat) : trClean2 cls ≤ trClean3 cls := by
  dsimp only [trClean3]; iterate 8 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

theorem s0_next_ok : s0Clean.next t4 = t5 ∧ s0Clean.ok t4 = true :=
  ⟨(stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ t4).trans t5_runs.2,
   (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ t4).trans
     (congrArg Option.isSome t5_runs.1)⟩

theorem s1_next_ok (cls : Nat → Nat) :
    (s1Clean cls).next t5 = trClean2 cls ∧ (s1Clean cls).ok t5 = true := by
  have hst : t5.at? 30 = some (StT "alice" stA0) := by
    dsimp only [t5, aliceTr, aliceTrOpt, stA0, dhsA]
    rw [show rnd (t4.length + 2) 32 = rnd 24 32 by rw [t4_length]]
    exact at?_append_at _ _ (by simp only [append_len, t4_length])
  have hpq : (((t5.append (RndE 32)).append (RndE (cls 0))).append
      (NetE (spqrSend stA0.spqr (rnd (t5.length + 1) (cls 0))).2.1)).at? 33 =
      some (NetE (key0Clean cls)) := by
    rw [show rnd (t5.length + 1) (cls 0) = coins0Clean cls by rw [t5_length]]
    exact at?_append_at _ _ (by simp only [append_len, t5_length])
  have hns : stA0.ns ≠ u32Max := by
    dsimp only [stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]; decide
  have hr := Runs.messageEncryptGen hst hns hpq
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5).trans
      (congrArg Option.isSome hr.1)⟩

theorem s2_next_ok (cls : Nat → Nat) :
    s2Clean.next (trClean2 cls) = trClean3 cls ∧ s2Clean.ok (trClean2 cls) = true := by
  obtain ⟨_, _, _, _, ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ :=
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.t4_entry_facts
  have h52 : t5 ≤ trClean2 cls := encTrGen_le _ _ _ _ _ _
  have h42 : t4 ≤ trClean2 cls :=
    Trace.le_trans _ _ _ (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.aliceTrOpt_le _ _ _ _ _ _ _ _) h52
  have hek : (trClean2 cls).at? 25 = some (NetE o1.ek) := by
    refine at?_mono h52 ?_; dsimp only [t5, aliceTr, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hct : (trClean2 cls).at? 26 = some (NetE o1.ct) := by
    refine at?_mono h52 ?_; dsimp only [t5, aliceTr, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hmsg : (trClean2 cls).at? 37 = some (NetE (m0Clean cls)) := by
    dsimp only [trClean2, encTrGen, m0Clean, pt0Clean, coins0Clean]; rw [t5_length]
    exact at?_append_at _ _ (by simp only [append_len, t5_length])
  have hpq : (((trClean2 cls).append (RndE 32)).append (NetE (key0Clean cls))).at? 33 =
      some (NetE (key0Clean cls)) := by
    refine at?_mono (le_append_of_le (Trace.append_le _ _) _) ?_
    dsimp only [trClean2, encTrGen]
    rw [show rnd (t5.length + 1) (cls 0) = coins0Clean cls by rw [t5_length]]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t5_length]))
  have hrs : ratchetState (stB20Clean cls)
      (encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean).ratchetKey
      (rnd (trClean2 cls).length 32) = (stB20'Clean cls, cBClean) := by rw [trClean2_length]; rfl
  have hset : setRecvChain (stB20'Clean cls).recv cB'Clean = [cB'Clean] := by
    simp [setRecvChain, stB20'Clean, ratchetState, cB'Clean, cBClean, stB20Clean, bobSt0,
      maxReceiverChains]
  have hspqr : spqrRecv (stB20'Clean cls).spqr (pqm0Clean cls) 1 =
      some (recvSt (spqrInit keys1.pqr spqrB2A) (pqm0Clean cls), key0Clean cls) := by
    have h0 := Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.spqrRecv_init_b2a_1
      keys1.pqr (pqm0Clean cls) (bytesToLiteral_spqrSendMsg _ _)
    have hk0 : DY.Spqr.spqrChainKey keys1.pqr DY.Libsignal.TripleRatchet.spqrA2B
        (DY.Spqr.encodeSpqrIndexTerm 1) = key0Clean cls := by
      dsimp only [key0Clean, spqrSend, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        spqrInit]; rw [DY.BytesView.view_pack]
    exact h0.trans (congrArg (fun k => some (_, k)) hk0)
  have hseed : (kdfCk stA0.cks).2 = seedB0Clean := by
    show (kdfCk (createChain keys1.rk (dhPk spkB) dhsA).2).2 =
      (kdfCk (createChain keys1.rk (dhPk dhsA) spkB).2).2
    rw [createChain_comm keys1.rk dhsA spkB]
  have hr := runs_cast (a2 := 46) (t2 := trClean3 cls)
    (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1)
    (msg := encSig stA0 (coins0Clean cls) (key0Clean cls) pt0Clean)
    (t := m0Clean cls) (st' := stB20'Clean cls) (c := cBClean) (c' := cB'Clean)
    (seed := seedB0Clean) (pq := key0Clean cls) (m := pt0Clean)
    (at?_mono h42 hb9) (at?_mono h42 hs13) (at?_mono h42 hp19) rfl (at?_mono h42 ha1) hek hct
    (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) hrs rfl hspqr hpq
    (mac_ok hseed rfl rfl) (dec_ok hseed) (stOut := stB2Clean cls) (by rw [hset]; rfl))
    (by
      dsimp only [encSig, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]
      rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [append_len, trClean2_length])
    (by
      dsimp only [encSig, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpt]
      rw [skipTr_zero _ _ _ _ _ _ rfl]
      dsimp only [trClean3, stB20'Clean, ratchetState, stB20Clean, bobSt0]
      simp only [append_len, trClean2_length]; rfl)
  exact ⟨(stepIn_next DY.Libsignal.Composed.bobStart.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.Composed.bobStart.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem s3_next_ok (cls : Nat → Nat) :
    (s3Clean cls).next (trClean3 cls) = trClean4 cls ∧ (s3Clean cls).ok (trClean3 cls) = true := by
  have hst : (trClean3 cls).at? 46 = some (StT "bob" (stB2Clean cls)) := by
    dsimp only [trClean3]; exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
  have hpq : ((((trClean3 cls).append (RndE 32)).append (RndE (cls 1))).append
      (NetE (spqrSend (stB2Clean cls).spqr (rnd ((trClean3 cls).length + 1) (cls 1))).2.1)).at? 49 =
      some (NetE (key1Clean cls)) := by
    rw [show rnd ((trClean3 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean3_length]]
    exact at?_append_at _ _ (by simp only [append_len, trClean3_length])
  have hns : (stB2Clean cls).ns ≠ u32Max := by
    dsimp only [stB2Clean, stB20'Clean, ratchetState, stB20Clean, bobSt0]; decide
  have hr := Runs.messageEncryptGen hst hns hpq
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem s4_next_ok (cls : Nat → Nat) :
    s4Clean.next (trClean4 cls) = trClean5 cls ∧ s4Clean.ok (trClean4 cls) = true := by
  have h24 : trClean2 cls ≤ trClean4 cls :=
    Trace.le_trans _ _ _ (trClean2_le_trClean3 cls) (encTrGen_le _ _ _ _ _ _)
  have hst : (trClean4 cls).at? 36 = some (StT "alice" (stA1Clean cls)) := by
    refine at?_mono h24 ?_; dsimp only [trClean2, encTrGen, stA1Clean]
    rw [show rnd (t5.length + 1) (cls 0) = coins0Clean cls by rw [t5_length]]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t5_length]))
  have hmsg : (trClean4 cls).at? 53 = some (NetE (m1Clean cls)) := by
    dsimp only [trClean4, encTrGen, m1Clean, pt1Clean, coins1Clean]; rw [trClean3_length]
    exact at?_append_at _ _ (by simp only [append_len, trClean3_length])
  have hpq : (((trClean4 cls).append (RndE 32)).append
      (NetE (recvKey (stA1Clean cls).spqr (pqm1Clean cls)))).at? 49 =
      some (NetE (key1Clean cls)) := by
    refine at?_mono (le_append_of_le (Trace.append_le _ _) _) ?_
    dsimp only [trClean4, encTrGen]
    rw [show rnd ((trClean3 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean3_length]]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, trClean3_length]))
  have hne : dhPk spkB ≠ dhPk dhsB1Clean := dhPk_rnd_ne (by decide)
  have ho1 : o1.spk = dhPk spkB := rfl
  have hrs : ratchetState (stA1Clean cls)
      (encSig (stB2Clean cls) (coins1Clean cls) (key1Clean cls) pt1Clean).ratchetKey
      (rnd (trClean4 cls).length 32) = (stA3'Clean cls, cA1RawClean) := by
    rw [trClean4_length]; rfl
  have hset : setRecvChain (stA3'Clean cls).recv cA1Clean = [cA0Clean, cA1Clean] := by
    simp [setRecvChain, stA3'Clean, ratchetState, cA1Clean, cA1RawClean, stA1Clean, encSt,
      stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, cA0Clean, ho1, hne,
      maxReceiverChains]
  have hfind : findRecvChain (stA1Clean cls).recv (dhPk dhsB1Clean) = none := by
    simp [findRecvChain, stA1Clean, encSt, stA0,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, ho1, hne]
  have hspqr : spqrRecv (stA3'Clean cls).spqr (pqm1Clean cls) 1 =
      some ((stA4Clean cls).spqr, recvKey (stA1Clean cls).spqr (pqm1Clean cls)) := by
    dsimp only [stA3'Clean, ratchetState, pqm1Clean, stA4Clean, stA1Clean, encSt]
    unfold spqrRecv DY.Spqr.spqrEmptyMsg
    rw [bytesToLiteral_spqrSendMsg, spqrSend_st_not_init]; rfl
  have hseed : (kdfCk (stB2Clean cls).cks).2 = seedA1Clean := by
    show (kdfCk (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1Clean).2).2 =
      (kdfCk (createChain (createChain keys1.rk (dhPk spkB) dhsA).1 (dhPk dhsB1Clean) dhsA).2).2
    rw [createChain_comm keys1.rk dhsA spkB, createChain_comm _ dhsA dhsB1Clean]
  have hr := runs_cast (a2 := 60) (t2 := trClean5 cls)
    (Runs.messageDecrypt_ratchet (st := stA1Clean cls)
    (st' := stA3'Clean cls) (c := cA1RawClean) (c' := cA1Clean)
    (msg := encSig (stB2Clean cls) (coins1Clean cls) (key1Clean cls) pt1Clean)
    (t := m1Clean cls) (pq := key1Clean cls) (seed := seedA1Clean) (m := pt1Clean)
    hst hmsg (parse_encMsg _ _ _ _) rfl hfind (x25519LowOrder_dhPk dhsB1Clean) hrs rfl hspqr hpq
    (mac_ok hseed rfl rfl) (dec_ok hseed) (stOut := stA4Clean cls) (by rw [hset]; rfl))
    (by
      dsimp only [encSig, stB2Clean, stB20'Clean, ratchetState, stB20Clean, bobSt0]
      rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [append_len, trClean4_length])
    (by
      dsimp only [encSig, stB2Clean, stB20'Clean, ratchetState, stB20Clean, bobSt0]
      rw [skipTr_zero _ _ _ _ _ _ rfl]
      dsimp only [trClean5, stA3'Clean, ratchetState, stA1Clean, encSt, stA0,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]; rfl)
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem runSteps_ssClean (cls : Nat → Nat) :
    runSteps (ssClean cls 0) t4 = t4 ∧
    runSteps (ssClean cls 1) t4 = trClean1 ∧
    runSteps (ssClean cls 2) t4 = trClean2 cls ∧
    runSteps (ssClean cls 3) t4 = trClean3 cls ∧
    runSteps (ssClean cls 4) t4 = trClean4 cls ∧
    runSteps (ssClean cls 5) t4 = trClean5 cls := by
  simp only [ssClean, cleanCallSteps, List.take, runSteps,
    (s0_next_ok).1, (s1_next_ok cls).1, (s2_next_ok cls).1, (s3_next_ok cls).1, (s4_next_ok cls).1,
    and_self]

theorem stepsWF_cleanCallSteps {cls : Nat → Nat} (hv : ValidCoinLens cls) :
    StepsWF (cleanCallSteps cls) t4 := by
  have hcur_t5_30 : isCurrentSnapshot t5 30 = true := by
    dsimp only [t5, aliceTr, aliceTrOpt]
    exact isCurrentSnapshot_self _ _ _ (by simp only [append_len, t4_length])
  have hst_tr2_36 : (trClean2 cls).at? 36 = some (StT "alice" (stA1Clean cls)) := by
    dsimp only [trClean2, encTrGen, stA1Clean]
    rw [show rnd (t5.length + 1) (cls 0) = coins0Clean cls by rw [t5_length]]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t5_length]))
  have hcur_tr2_36 : isCurrentSnapshot (trClean2 cls) 36 = true := by
    dsimp only [trClean2, encTrGen]
    exact isCurrentSnapshot_non _ rfl
      (isCurrentSnapshot_self _ _ _ (by simp only [append_len, t5_length]))
  have hcur_tr3_36 : isCurrentSnapshot (trClean3 cls) 36 = true := by
    dsimp only [trClean3]
    refine isCurrentSnapshot_st_ne (at?_mono ?hle hst_tr2_36) (by decide) ?_
    · iterate 7 refine le_append_of_le ?_ _
      exact Trace.append_le _ _
    · iterate 8 refine isCurrentSnapshot_non _ rfl ?_
      exact hcur_tr2_36
  have hcur_tr3_46 : isCurrentSnapshot (trClean3 cls) 46 = true := by
    dsimp only [trClean3]
    exact isCurrentSnapshot_self _ _ _ (by simp only [append_len, trClean2_length])
  have hcur_tr4_36 : isCurrentSnapshot (trClean4 cls) 36 = true := by
    dsimp only [trClean4, encTrGen]
    refine isCurrentSnapshot_non _ rfl ?_
    refine isCurrentSnapshot_st_ne
      (at?_mono (Trace.le_trans _ _ _ (trClean2_le_trClean3 cls)
        (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le
          (Trace.append_le _ _) _) _) _) _)) hst_tr2_36)
      (by decide) ?_
    iterate 5 refine isCurrentSnapshot_non _ rfl ?_
    exact hcur_tr3_36
  dsimp only [cleanCallSteps, StepsWF]
  refine ⟨trivial, trivial, ?_⟩
  rw [(s0_next_ok).1]
  refine ⟨hcur_t5_30, ⟨hv 0 (by decide),
    Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [t5_length])⟩, ?_⟩
  rw [(s1_next_ok cls).1]
  refine ⟨trivial, trivial, ?_⟩
  rw [(s2_next_ok cls).1]
  refine ⟨hcur_tr3_46, ⟨hv 1 (by decide),
    Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [trClean3_length])⟩, ?_⟩
  rw [(s3_next_ok cls).1]
  exact ⟨hcur_tr4_36, trivial, trivial⟩

theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls] at h; exact ⟨_, rfl⟩

theorem stepsWF_append_right :
    ∀ (xs : List Step) {ys : List Step} {tr : ExecTrace},
      StepsWF (xs ++ ys) tr → StepsWF ys (runSteps xs tr)
  | [], _, _, h => h
  | _ :: xs, _, _, ⟨_, _, h⟩ => stepsWF_append_right xs h

structure PeeledCall where
  pre : List Step
  s : Step
  v : List VisEntry

def evsRange (j k : Nat) : List CliEvent :=
  if _ : j < k then .run (ev j) :: evsRange (j + 1) k else []
termination_by k - j

theorem evsRange_self (k : Nat) : evsRange k k = [] := by unfold evsRange; simp

theorem evsRange_lt {j k : Nat} (h : j < k) : evsRange j k = .run (ev j) :: evsRange (j + 1) k := by
  conv => lhs; unfold evsRange
  simp [h]

theorem evsRange_snoc {j k : Nat} (h : j ≤ k) :
    evsRange j (k + 1) = evsRange j k ++ [.run (ev k)] := by
  by_cases hlt : j < k
  · rw [evsRange_lt (by omega), evsRange_lt hlt, List.cons_append, evsRange_snoc hlt]
  · obtain rfl : j = k := by omega
    rw [evsRange_self, List.nil_append, evsRange_lt (by omega), evsRange_self]
termination_by k - j

theorem rcprTrace_take_eq_evsRange : ∀ {k : Nat}, k ≤ 5 → rcprTrace.take k = evsRange 0 k
  | 0, _ => by simp [evsRange_self]
  | k + 1, hk => by
    rw [rcprTrace_take_succ (by omega), rcprTrace_take_eq_evsRange (by omega), evsRange_snoc (Nat.zero_le k)]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
