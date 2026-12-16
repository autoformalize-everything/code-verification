/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.WitnessParse
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
public import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Clean 5-Step Symbolic Schedule (`CleanTrace.lean`)

Defines the 5-step symbolic trace `cleanCallSteps cls` (`s0Clean..s4Clean`) matching Calls `0..4`
of `KeepOpkCli.trace` (`aliceStart`, `messageEncrypt`, `bobStart` consuming Bob's OPK, second
`aliceStart`, second `messageEncrypt`), delegating shared trace primitives to `CleanTraceKit`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace

open DY (Bytes ExecTrace Participant Trace Traceful ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Spqr (spqrInit spqrSend spqrRecv spqrChainKey encodeSpqrIndexTerm zeroKey)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut HandshakeKeys PQXDHEvent PQXDHState
   aliceAgreement agree pqxdhIkm pqxdhKdf serializedIk errToOption)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain kdfCk createChain setRecvChain consumeMessageKey skippedSeeds
   isCurrentSnapshot maxReceiverChains spqrA2B spqrB2A u32Max)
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
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step stepIn newIndices
   setupTrace setupRandoms setupSent setupPublic setupSecret runSteps runTrace
   StepsWF StepsStateFaithful ModelRunWF PreKeyRep TrialCtx
   honestKeysOf honestSaltsOf storedStates storedSecrets bobTrials)
open DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCli)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs bobSt0 bobAgreement_honest_opk encSt encMsg encSig parse_encMsg
   ratchetState recvSt mac_ok dec_ok rnd createChain_comm agree_comm kemDecap_kemEncap
   registerIdentityTr genSignedPrekeyTr genPQPrekeyTr genOneTimePrekeyTr
   aliceOutOpk aliceOutOpt aliceSt aliceTrOpk aliceTrOpt skipTr
   StP StT RndE NetE EvP EvT EvC)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB spkNonce pqskB pqNonce opkB
   bhOpk khOpk mhOpk oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk stB00Opk stB0'Opk cBOpk cB'Opk seedB0Opk seedB0Opk_eq
   t1 t2 t3 t4 t4Opk t5Opk t7Opk
   t1_length t2_length t3_length t4_length t4Opk_length t5Opk_length t7Opk_length
   t4Opk_reach t5Opk_runs t5Opk_stA0Opk_at)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (mkRecords)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (setupTrace_true_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (modelRunWF_of_append)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (p2 p2_fields_base p5 p5_fields_base)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (someEventB_nil someEventB_non someEventB_ev storedSecrets_append_non storedSecrets_append_st
   storedSecrets_encTrGen storedStates_append_non storedStates_append_st storedStates_encTrGen
   newRandoms_nil_append_non newRandoms_nil_append_rnd setupSent_at_append_non
   setupSent_at_append_net stateFaithfulBool)

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at at?_append_self_proj at?_append_of_lt
   runs_cast stepIn_next stepIn_isSome stepIn_preCond_iff encTrGen encTrGen_length encTrGen_le
   x25519LowOrder_dhPk isCanonicalKey_dhPk bytesToLiteral_spqrSendMsg spqrRecv_init_b2a_1
   skipTr_zero isCurrentSnapshot_self isCurrentSnapshot_non aliceTrOpt_le t4_entry_facts)

theorem Runs.messageEncryptGen {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes}
    (hst : tr.at? stH = some (StT me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1)).at? pqH = some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl pqH) tr (tr.length + 6)
      (encTrGen tr me stH cl st pq) :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.Runs.messageEncryptGen hst hns hpq

/-! ## 1. Setup Equations, Clean Steps `s0Clean .. s4Clean`, and Traces `trClean2 .. trClean5` -/

/-- Valid SPQR coin lengths for the two `send` calls (`ev 1` and `ev 4`). -/
def ValidCoinLens (cls : Nat → Nat) : Prop :=
  (cls 0 = 0 ∨ cls 0 = 32 ∨ cls 0 = 64) ∧ (cls 1 = 0 ∨ cls 1 = 32 ∨ cls 1 = 64)

theorem setupTrace_eq_t4Opk {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    setupTrace r = t4Opk := by
  have heq : setupTrace r = setupTrace (mkRecords true) := by unfold setupTrace; rw [ha, hb, ho]; rfl
  exact heq.trans setupTrace_true_eq

theorem setupRandoms_len_eq {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    (setupRandoms r).length = (if r.withOpk then 7 else 6) := by
  unfold setupRandoms; rw [setupTrace_eq_t4Opk ha hb ho, ← setupTrace_true_eq, ho]
  exact Symbolic.Swarm.CREF.TR.setupRandoms_length (mkRecords true) (by decide)

theorem t4_le_t4Opk : t4 ≤ t4Opk := by
  dsimp only [t4Opk, genOneTimePrekeyTr]
  iterate 3 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

def s0Clean : Step := .aliceStart "alice" "bob" 4 6 bhOpk
def s1Clean (cls : Nat → Nat) : Step := .messageEncrypt "alice" 34 (cls 0) 37
def s2Clean : Step := .bobStart "bob" "alice" khOpk 1 mhOpk 37 1
def s3Clean : Step := .aliceStart "alice" "bob" 4 6 bhOpk
def s4Clean (cls : Nat → Nat) : Step := .messageEncrypt "alice" 60 (cls 1) 63

def cleanCallSteps (cls : Nat → Nat) : List Step :=
  [s0Clean, s1Clean cls, s2Clean, s3Clean, s4Clean cls]

theorem cleanCallSteps_length (cls : Nat → Nat) : (cleanCallSteps cls).length = 5 := rfl

def ssClean (cls : Nat → Nat) (k : Nat) : List Step := (cleanCallSteps cls).take k

theorem ssClean_succ {cls : Nat → Nat} {k : Nat} {s : Step}
    (hs : (cleanCallSteps cls)[k]? = some s) :
    ssClean cls (k + 1) = ssClean cls k ++ [s] := by
  unfold ssClean; rw [List.take_add_one, hs, Option.toList_some]

def pt0Clean : Bytes := rnd 35 32
def coins0Clean (cls : Nat → Nat) : Bytes := rnd 36 (cls 0)
def key0Clean (cls : Nat → Nat) : Bytes := (spqrSend stA0Opk.spqr (coins0Clean cls)).2.1
def pqm0Clean (cls : Nat → Nat) : Bytes := (spqrSend stA0Opk.spqr (coins0Clean cls)).2.2
def stA1Clean (cls : Nat → Nat) : TRState := encSt stA0Opk (coins0Clean cls)
def m0Clean (cls : Nat → Nat) : Bytes := encMsg stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean
def trClean2 (cls : Nat → Nat) : ExecTrace :=
  encTrGen t5Opk "alice" 34 (cls 0) stA0Opk (key0Clean cls)

theorem key0Clean_eq (cls : Nat → Nat) : key0Clean cls = key0Opk := by
  unfold key0Clean key0Opk spqrSend; dsimp only [stA0Opk, aliceSt, spqrInit]
  rw [DY.BytesView.view_pack]

theorem spqrChainKey_keysOpk_eq :
    spqrChainKey keysOpk.pqr spqrA2B (encodeSpqrIndexTerm 1) = key0Opk := by
  unfold key0Opk spqrSend; dsimp only [stA0Opk, aliceSt, spqrInit]; rw [DY.BytesView.view_pack]

theorem trClean2_length (cls : Nat → Nat) : (trClean2 cls).length = 42 := by
  rw [trClean2, encTrGen_length, t5Opk_length]

def stB1Clean (cls : Nat → Nat) : TRState :=
  { stB0'Opk with
    recv := [cB'Opk]
    spqr := recvSt (spqrInit keysOpk.pqr spqrB2A) (pqm0Clean cls) }

def trClean3 (cls : Nat → Nat) : ExecTrace :=
  let tr1 := (((trClean2 cls).append (RndE 32)).append (NetE key0Opk)).append
    (EvP (.OPKUsed "bob" (dhPk opkB)))
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsAOpk) (dhPk dhsB1Opk)))).append
      (EvT (.HonestDH (stB0'Opk.sessionInfo "bob") dhsB1Opk 0))).append
      (EvC (.HandshakeSession (stB0'Opk.sessionInfo "bob") 45))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsAOpk) 0 pt0Clean))).append
    (EvT (.MessageKey (stB0'Opk.sessionInfo "bob") .receiver seedB0Opk (key0Clean cls) 0 2 51))).append
    (StT "bob" (stB1Clean cls))

theorem trClean3_length (cls : Nat → Nat) : (trClean3 cls).length = 52 := by
  dsimp only [trClean3]; simp only [append_len, trClean2_length]

theorem trClean2_le_trClean3 (cls : Nat → Nat) : trClean2 cls ≤ trClean3 cls := by
  dsimp only [trClean3]; iterate 9 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

def o2Clean : AliceHandshakeOut :=
  aliceOutOpk t7Opk ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)

def keys2Clean : HandshakeKeys := o2Clean.keys
def dhsA2Clean : Bytes := rnd 54 32
def stA2_0Clean : TRState := aliceSt "bob" o2Clean dhsA2Clean

def trClean4 (cls : Nat → Nat) : ExecTrace :=
  aliceTrOpk (trClean3 cls) "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)

theorem trClean4_length (cls : Nat → Nat) : (trClean4 cls).length = 61 := by
  dsimp only [trClean4, aliceTrOpk, aliceTrOpt]; simp only [append_len, trClean3_length]

theorem aliceOutOpk_trClean3_eq (cls : Nat → Nat) :
    aliceOutOpk (trClean3 cls) ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB) = o2Clean := by
  dsimp only [o2Clean, aliceOutOpk,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
  rw [trClean3_length, t7Opk_length]

def pt1Clean : Bytes := rnd 61 32
def coins1Clean (cls : Nat → Nat) : Bytes := rnd 62 (cls 1)
def key1Opk : Bytes := spqrChainKey keys2Clean.pqr spqrA2B (encodeSpqrIndexTerm 1)
def key1Clean (cls : Nat → Nat) : Bytes := (spqrSend stA2_0Clean.spqr (coins1Clean cls)).2.1
def pqm1Clean (cls : Nat → Nat) : Bytes := (spqrSend stA2_0Clean.spqr (coins1Clean cls)).2.2
def stA2_1Clean (cls : Nat → Nat) : TRState := encSt stA2_0Clean (coins1Clean cls)
def m1Clean (cls : Nat → Nat) : Bytes :=
  encMsg stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean
def trClean5 (cls : Nat → Nat) : ExecTrace :=
  encTrGen (trClean4 cls) "alice" 60 (cls 1) stA2_0Clean (key1Clean cls)

theorem key1Clean_eq (cls : Nat → Nat) : key1Clean cls = key1Opk := by
  unfold key1Clean key1Opk spqrSend; dsimp only [stA2_0Clean, aliceSt, spqrInit]
  rw [DY.BytesView.view_pack]; rfl

theorem trClean5_length (cls : Nat → Nat) : (trClean5 cls).length = 68 := by
  rw [trClean5, encTrGen_length, trClean4_length]

def cleanPreKeyRep (cls : Nat → Nat) (k : Nat) : PreKeyRep :=
  if k = 2 then { ek := oOpk.ek, ct := oOpk.ct, msg := m0Clean cls }
  else { ek := o2Clean.ek, ct := o2Clean.ct, msg := m1Clean cls }

/-! ## 2. `Step.next`, `Step.ok`, `ModelRunWF`, and `¬ ReadCollisionCli` -/

theorem s0_next_ok : s0Clean.next t4Opk = t5Opk ∧ s0Clean.ok t4Opk = true :=
  ⟨(stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ t4Opk).trans t5Opk_runs.2,
   (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ t4Opk).trans
     (congrArg Option.isSome t5Opk_runs.1)⟩

theorem s1_next_ok (cls : Nat → Nat) :
    (s1Clean cls).next t5Opk = trClean2 cls ∧ (s1Clean cls).ok t5Opk = true := by
  have hpq : (((t5Opk.append (RndE 32)).append (RndE (cls 0))).append
      (NetE (spqrSend stA0Opk.spqr (rnd (t5Opk.length + 1) (cls 0))).2.1)).at? 37 =
      some (NetE (key0Clean cls)) := by
    rw [show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_append_at _ (NetE (key0Clean cls)) (by simp only [append_len, t5Opk_length])
  have hr := runs_cast (Runs.messageEncryptGen (tr := t5Opk) (stH := 34) (cl := cls 0) (pqH := 37)
    (st := stA0Opk) (pq := key0Clean cls) t5Opk_stA0Opk_at (by decide) hpq)
    (by rw [t5Opk_length]) rfl
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5Opk).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ t5Opk).trans
      (congrArg Option.isSome hr.1)⟩

theorem s2_next_ok (cls : Nat → Nat) :
    s2Clean.next (trClean2 cls) = trClean3 cls ∧ s2Clean.ok (trClean2 cls) = true := by
  obtain ⟨ht1, ht2, ht3, ht4, ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_entry_facts
  have h5_2 : t5Opk ≤ trClean2 cls := encTrGen_le _ _ _ _ _ _
  have h4o_2 : t4Opk ≤ trClean2 cls := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h5_2
  have h4_2 : t4 ≤ trClean2 cls := Trace.le_trans _ _ _ t4_le_t4Opk h4o_2
  have hopk24 : (trClean2 cls).at? 24 = some (StP "bob" { kind := .oneTimePrekey, sk := opkB }) := by
    refine at?_mono h4o_2 ?_; dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]
    exact at?_mono (Trace.append_le _ _) (at?_append_at _ _ (by simp only [append_len, t4_length]))
  have hek : (trClean2 cls).at? 29 = some (NetE oOpk.ek) := by
    refine at?_mono h5_2 ?_; dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (le_append_of_le (Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))
  have hct : (trClean2 cls).at? 30 = some (NetE oOpk.ct) := by
    refine at?_mono h5_2 ?_; dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length]))
  have hmsg : (trClean2 cls).at? 41 = some (NetE (m0Clean cls)) := by
    dsimp only [trClean2, encTrGen, m0Clean]
    rw [show rnd t5Opk.length 32 = pt0Clean by rw [t5Opk_length]; rfl,
        show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, t5Opk_length])
  have hpq : (((trClean2 cls).append (RndE 32)).append (NetE key0Opk)).at? 37 =
      some (NetE (key0Clean cls)) := by
    refine at?_mono (le_append_of_le (Trace.append_le _ _) _) ?_
    dsimp only [trClean2, encTrGen]
    rw [show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ (NetE (key0Clean cls)) (by simp only [append_len, t5Opk_length]))
  have hrecv : spqrRecv stB0'Opk.spqr (pqm0Clean cls) 1 =
      some (recvSt (spqrInit keysOpk.pqr spqrB2A) (pqm0Clean cls), key0Opk) :=
    (spqrRecv_init_b2a_1 keysOpk.pqr (pqm0Clean cls) (bytesToLiteral_spqrSendMsg _ _)).trans
      (congrArg (fun k => some (_, k)) spqrChainKey_keysOpk_eq)
  have hopkUnused :
      (!DY.Libsignal.PQXDH.opkUsedB (((trClean2 cls).append (RndE 32)).append (NetE key0Opk))
        "bob" (dhPk opkB)) = true := by
    unfold DY.Libsignal.PQXDH.opkUsedB
    rw [show DY.Libsignal.TripleRatchet.anyEventOnTrace PQXDHEvent
        (((trClean2 cls).append (RndE 32)).append (NetE key0Opk)) _ = false by
      refine someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl ?_)
      dsimp only [trClean2, encTrGen]; iterate 7 refine someEventB_non _ _ _ rfl ?_
      dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
      iterate 3 refine someEventB_non _ _ _ rfl ?_
      refine someEventB_ev _ _ _ rfl ?_; iterate 5 refine someEventB_non _ _ _ rfl ?_
      dsimp only [t4Opk, genOneTimePrekeyTr]
      refine someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl
        (someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl ?_)))
      rw [ht4]; dsimp only [genPQPrekeyTr]
      iterate 3 refine someEventB_non _ _ _ rfl ?_
      refine someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl ?_))
      rw [ht3]; dsimp only [genSignedPrekeyTr]
      iterate 3 refine someEventB_non _ _ _ rfl ?_
      refine someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl (someEventB_non _ _ _ rfl ?_))
      rw [ht2]; dsimp only [registerIdentityTr]
      iterate 3 refine someEventB_non _ _ _ rfl ?_
      refine someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl ?_)
      rw [ht1]; dsimp only [registerIdentityTr]
      iterate 3 refine someEventB_non _ _ _ rfl ?_
      exact someEventB_ev _ _ _ rfl (someEventB_non _ _ _ rfl (someEventB_nil _))]
    rfl
  have hset : setRecvChain stB0'Opk.recv cB'Opk = [cB'Opk] := by
    simp [setRecvChain, stB0'Opk, ratchetState, cB'Opk, cBOpk, stB00Opk, bobSt0, maxReceiverChains]
  have hrs : ratchetState
      (bobSt0 "alice" ikB spkB (dhPk ikA) keysOpk
        (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean))
      (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean).ratchetKey
      (rnd (trClean2 cls).length 32) = (stB0'Opk, cBOpk) := by rw [trClean2_length]; rfl
  obtain ⟨hr1, hr2⟩ := Runs.bobStartOpk (kh := khOpk) (mh := mhOpk) (keys := keysOpk)
    (msg := encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean)
    (t := m0Clean cls) (st' := stB0'Opk) (c := cBOpk) (c' := cB'Opk)
    (seed := seedB0Opk) (pq := key0Clean cls) (m := pt0Clean)
    (at?_mono h4_2 hb9) (at?_mono h4_2 hs13) (at?_mono h4_2 hp19) rfl hopk24
    (at?_mono h4_2 ha1) hek hct (isCanonicalKey_dhPk _)
    (bobAgreement_honest_opk ikA (rnd t4Opk.length 32) ikB spkB pqskB opkB
      (rnd (t4Opk.length + 1) 32))
    hmsg (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsAOpk) hrs rfl hrecv hpq
    (mac_ok seedB0Opk_eq rfl rfl) (dec_ok seedB0Opk_eq) hopkUnused (stOut := stB1Clean cls)
    (by rw [hset]; rfl)
  have hr2' : ((DY.Libsignal.Composed.bobStart "bob" "alice" khOpk 1 mhOpk 37 1).run
      (trClean2 cls)).2.val = trClean3 cls := by
    dsimp only [encSig, stA0Opk, aliceSt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpk,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.bobOutOpt] at hr2
    rw [skipTr_zero _ _ _ _ _ _ rfl] at hr2
    refine hr2.trans ?_
    dsimp only [trClean3, stB0'Opk, ratchetState, stB00Opk, bobSt0, cBOpk]
    simp only [append_len, trClean2_length]; rfl
  exact ⟨(stepIn_next DY.Libsignal.Composed.bobStart.reachability _ _).trans hr2',
    (stepIn_isSome DY.Libsignal.Composed.bobStart.reachability _ _).trans
      (congrArg Option.isSome hr1)⟩

theorem s3_next_ok (cls : Nat → Nat) :
    s3Clean.next (trClean3 cls) = trClean4 cls ∧ s3Clean.ok (trClean3 cls) = true := by
  obtain ⟨_, _, _, _, _, ha4, hb6, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_entry_facts
  have h4o_3 : t4Opk ≤ trClean3 cls :=
    Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _)
      (Trace.le_trans _ _ _ (encTrGen_le _ _ _ _ _ _) (trClean2_le_trClean3 cls))
  have h4_3 : t4 ≤ trClean3 cls := Trace.le_trans _ _ _ t4_le_t4Opk h4o_3
  have hopk : (trClean3 cls).at? 25 = some (NetE (dhPk opkB)) := by
    refine at?_mono h4o_3 ?_; dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]
    exact at?_append_at _ _ (by simp only [append_len, t4_length])
  have hr := Runs.aliceStartOpk (tr := trClean3 cls) (a := "alice") (b := "bob")
    (idH := 4) (regB := 6) (h := bhOpk) (oi := 25)
    (at?_mono h4_3 ha4) (at?_mono h4_3 hb6)
    (at?_mono h4_3 hs14) (at?_mono h4_3 hs15) (at?_mono h4_3 hp20) (at?_mono h4_3 hp21)
    (DY.Signature.verify_sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)))
    (DY.Signature.verify_sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)))
    rfl hopk (x25519LowOrder_dhPk spkB) (by simp [x25519LowOrder_dhPk])
  exact ⟨(stepIn_next DY.Libsignal.Composed.aliceStart.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.Composed.aliceStart.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem trClean4_stA2_0_at (cls : Nat → Nat) :
    (trClean4 cls).at? 60 = some (StT "alice" stA2_0Clean) := by
  dsimp only [trClean4, aliceTrOpk, aliceTrOpt]
  rw [show aliceOutOpt (trClean3 cls) ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) =
        o2Clean from aliceOutOpk_trClean3_eq cls,
      show rnd ((trClean3 cls).length + 2) 32 = dhsA2Clean by rw [trClean3_length]; rfl]
  exact at?_append_at _ (StT "alice" stA2_0Clean) (by simp only [append_len, trClean3_length])

theorem s4_next_ok (cls : Nat → Nat) :
    (s4Clean cls).next (trClean4 cls) = trClean5 cls ∧ (s4Clean cls).ok (trClean4 cls) = true := by
  have hpq : ((((trClean4 cls).append (RndE 32)).append (RndE (cls 1))).append
      (NetE (spqrSend stA2_0Clean.spqr (rnd ((trClean4 cls).length + 1) (cls 1))).2.1)).at? 63 =
      some (NetE (key1Clean cls)) := by
    rw [show rnd ((trClean4 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean4_length]; rfl]
    exact at?_append_at _ (NetE (key1Clean cls)) (by simp only [append_len, trClean4_length])
  have hr := runs_cast (Runs.messageEncryptGen (tr := trClean4 cls) (stH := 60) (cl := cls 1)
    (pqH := 63) (st := stA2_0Clean) (pq := key1Clean cls) (trClean4_stA2_0_at cls) (by decide) hpq)
    (by rw [trClean4_length]) rfl
  exact ⟨(stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans hr.2,
    (stepIn_isSome DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ _).trans
      (congrArg Option.isSome hr.1)⟩

theorem runTrace_ssClean_eqs {r : ProtocolSetup} (cls : Nat → Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    runTrace r (ssClean cls 0) = t4Opk ∧
    runTrace r (ssClean cls 1) = t5Opk ∧
    runTrace r (ssClean cls 2) = trClean2 cls ∧
    runTrace r (ssClean cls 3) = trClean3 cls ∧
    runTrace r (ssClean cls 4) = trClean4 cls ∧
    runTrace r (ssClean cls 5) = trClean5 cls := by
  have h0 := setupTrace_eq_t4Opk ha hb ho
  simp only [runTrace, ssClean, cleanCallSteps, h0, List.take, runSteps,
    s0_next_ok.1, (s1_next_ok cls).1, (s2_next_ok cls).1, (s3_next_ok cls).1, (s4_next_ok cls).1,
    and_self]

private theorem stateFaithful_cleanCallSteps (r : ProtocolSetup) (cls : Nat → Nat) :
    StepsStateFaithful r (cleanCallSteps cls) := by
  have hbool : stateFaithfulBool (cleanCallSteps (fun _ => 0)) = true := by decide +kernel
  have hmap : (cleanCallSteps cls).map Step.stateLoad? =
      (cleanCallSteps (fun _ => 0)).map Step.stateLoad? := rfl
  intro i j si sj p k b hij hsi hsj hli _ hlj
  have hjlt : j < 5 := by rw [← cleanCallSteps_length cls]; exact (List.getElem?_eq_some_iff.mp hsj).1
  have hilt : i < 5 := Nat.lt_trans hij hjlt
  have hi0 : ((cleanCallSteps (fun _ => 0)).map Step.stateLoad?)[i]? = some (some (p, k, true)) := by
    rw [← hmap, List.getElem?_map, hsi, Option.map_some, hli]
  have hj0 : ((cleanCallSteps (fun _ => 0)).map Step.stateLoad?)[j]? = some (some (p, k, b)) := by
    rw [← hmap, List.getElem?_map, hsj, Option.map_some, hlj]
  rw [List.getElem?_map] at hi0 hj0
  obtain ⟨si0, hsi0, hli0⟩ := Option.map_eq_some_iff.mp hi0
  obtain ⟨sj0, hsj0, hlj0⟩ := Option.map_eq_some_iff.mp hj0
  have hi := List.all_eq_true.mp hbool i (List.mem_range.mpr (by rw [cleanCallSteps_length]; exact hilt))
  have hj := List.all_eq_true.mp hi j (List.mem_range.mpr (by rw [cleanCallSteps_length]; exact hjlt))
  rw [hsi0, hsj0] at hj; dsimp only at hj; rw [hli0, hlj0] at hj; simp [hij] at hj

theorem modelRunWF_ssClean {r : ProtocolSetup} {cls : Nat → Nat} (k : Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true)
    (hv : ValidCoinLens cls) : ModelRunWF r (ssClean cls k) := by
  have hcur34 : isCurrentSnapshot t5Opk 34 = true := by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact isCurrentSnapshot_self _ _ _ (by simp only [append_len, t4Opk_length])
  have hcur60 : isCurrentSnapshot (trClean4 cls) 60 = true := by
    dsimp only [trClean4, aliceTrOpk, aliceTrOpt]
    exact isCurrentSnapshot_self _ _ _ (by simp only [append_len, trClean3_length])
  have hp1 : (s1Clean cls).PreCond t5Opk :=
    (stepIn_preCond_iff DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      ("alice", 34, cls 0, 37) t5Opk).mpr hcur34
  have hp4 : (s4Clean cls).PreCond (trClean4 cls) :=
    (stepIn_preCond_iff DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      ("alice", 60, cls 1, 63) (trClean4 cls)).mpr hcur60
  have hwf : StepsWF (cleanCallSteps cls) t4Opk := by
    refine ⟨trivial, trivial, ?_⟩; rw [s0_next_ok.1]
    refine ⟨hp1, ⟨hv.1, Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [t5Opk_length])⟩, ?_⟩
    rw [(s1_next_ok cls).1]; refine ⟨trivial, trivial, ?_⟩
    rw [(s2_next_ok cls).1]; refine ⟨trivial, trivial, ?_⟩
    rw [(s3_next_ok cls).1]
    exact ⟨hp4, ⟨hv.2, Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [trClean4_length])⟩, trivial⟩
  have hfull : ModelRunWF r (cleanCallSteps cls) :=
    ⟨setupRandoms_len_eq ha hb ho, setupTrace_eq_t4Opk ha hb ho ▸ t4Opk_reach,
     setupTrace_eq_t4Opk ha hb ho ▸ hwf, stateFaithful_cleanCallSteps r cls⟩
  rw [← List.take_append_drop k (cleanCallSteps cls)] at hfull
  exact modelRunWF_of_append hfull

theorem not_readCollisionCli_ssClean (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (cls : Nat → Nat) (k : Nat) (evs : List CliEvent)
    (hnkm : ∀ p x, ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S g p x) :
    ¬ ReadCollisionCli interp r S g (ssClean cls k) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hscol⟩
  have hmem : m ∈ cleanCallSteps cls :=
    List.mem_of_mem_take (by rw [show (cleanCallSteps cls).take k = ss₁ ++ m :: ss₂ from hss]; simp)
  simp only [cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hscol
  · exact hscol
  · rcases hscol with ⟨p, ek, ct, msg, _, _, _, _, hkm⟩; exact hnkm p ⟨ek, ct, msg⟩ hkm
  · exact hscol
  · exact hscol

/-! ## 3. `honestSaltsOf`, `storedStates`, `storedSecrets`, and `bobTrials` at `k = 2` and `k = 5` -/

private theorem hpq0_at (cls : Nat → Nat) : (trClean2 cls).at? 37 = some (NetE (key0Clean cls)) := by
  dsimp only [trClean2, encTrGen]
  rw [show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
  exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
    (at?_append_at _ (NetE (key0Clean cls)) (by simp only [append_len, t5Opk_length]))

theorem honestSaltsOf_2 {r : ProtocolSetup} (cls : Nat → Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    honestSaltsOf r (ssClean cls 2) = [zeroKey, key0Opk] := by
  have hs0 : (Step.aliceStart "alice" "bob" 4 6 bhOpk).next t4Opk = t5Opk := s0_next_ok.1
  have hs1 : (Step.messageEncrypt "alice" 34 (cls 0) 37).next t5Opk = trClean2 cls := (s1_next_ok cls).1
  unfold honestSaltsOf ssClean cleanCallSteps; rw [setupTrace_eq_t4Opk ha hb ho]
  simp only [List.take, honestKeysOf, s0Clean, s1Clean, Step.publishedSpqrKey?,
    DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx,
    DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx,
    hs0, hs1, t5Opk_length, show 35 + 2 = 37 by decide, show (37 = 35 + 3) = False by decide,
    ↓reduceIte, Option.toList, List.nil_append, List.append_nil, DY.Trace.getMessageSentAt_eq_1,
    hpq0_at, key0Clean_eq]

theorem honestSaltsOf_5 {r : ProtocolSetup} (cls : Nat → Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    honestSaltsOf r (ssClean cls 5) = [zeroKey, key0Opk, key1Opk] := by
  have hpq1 : (trClean5 cls).at? 63 = some (NetE (key1Clean cls)) := by
    dsimp only [trClean5, encTrGen]
    rw [show rnd ((trClean4 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean4_length]; rfl]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (Trace.append_le _ _) _) _) _)
      (at?_append_at _ (NetE (key1Clean cls)) (by simp only [append_len, trClean4_length]))
  have hs0 : (Step.aliceStart "alice" "bob" 4 6 bhOpk).next t4Opk = t5Opk := s0_next_ok.1
  have hs1 : (Step.messageEncrypt "alice" 34 (cls 0) 37).next t5Opk = trClean2 cls := (s1_next_ok cls).1
  have hs2 : (Step.bobStart "bob" "alice" khOpk 1 mhOpk 37 1).next (trClean2 cls) = trClean3 cls :=
    (s2_next_ok cls).1
  have hs3 : (Step.aliceStart "alice" "bob" 4 6 bhOpk).next (trClean3 cls) = trClean4 cls :=
    (s3_next_ok cls).1
  have hs4 : (Step.messageEncrypt "alice" 60 (cls 1) 63).next (trClean4 cls) = trClean5 cls :=
    (s4_next_ok cls).1
  unfold honestSaltsOf ssClean cleanCallSteps; rw [setupTrace_eq_t4Opk ha hb ho]
  simp only [List.take, honestKeysOf, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    Step.publishedSpqrKey?, DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx,
    DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx,
    hs0, hs1, hs2, hs3, hs4, t5Opk_length, trClean4_length, show 35 + 2 = 37 by decide,
    show 61 + 2 = 63 by decide, show (37 = 35 + 3) = False by decide,
    show (63 = 61 + 3) = False by decide, ↓reduceIte, Option.toList, List.nil_append,
    List.append_nil, DY.Trace.getMessageSentAt_eq_1, hpq0_at, hpq1, key0Clean_eq, key1Clean_eq]
  rfl

def storedStatesClean2 (cls : Nat → Nat) : List (DY.PersistentLocalState.LocalState TRState) :=
  [{ participant := "alice", state := stA0Opk },
   { participant := "alice", state := stA1Clean cls }]

def storedStatesClean5 (cls : Nat → Nat) : List (DY.PersistentLocalState.LocalState TRState) :=
  [{ participant := "alice", state := stA0Opk },
   { participant := "alice", state := stA1Clean cls },
   { participant := "bob", state := stB1Clean cls },
   { participant := "alice", state := stA2_0Clean },
   { participant := "alice", state := stA2_1Clean cls }]

theorem storedStates_2 {r : ProtocolSetup} (cls : Nat → Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    storedStates r (trClean2 cls) = storedStatesClean2 cls := by
  have h5 : storedStates r t5Opk = [{ participant := "alice", state := stA0Opk }] := by
    have h0 : storedStates r t4Opk = [] := by
      unfold storedStates newIndices; rw [setupTrace_eq_t4Opk ha hb ho, Nat.sub_self]; rfl
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    rw [storedStates_append_st _ r _ _ (by simp only [setupTrace_eq_t4Opk ha hb ho, append_len]; omega)]
    repeat rw [storedStates_append_non _ r _ rfl
      (by simp -failIfUnchanged only [setupTrace_eq_t4Opk ha hb ho, append_len]; omega)]
    rw [h0, List.nil_append, show rnd (t4Opk.length + 2) 32 = dhsAOpk by rw [t4Opk_length]]; rfl
  have hle : (setupTrace r).length ≤ t5Opk.length := by
    rw [setupTrace_eq_t4Opk ha hb ho, t4Opk_length, t5Opk_length]; decide
  dsimp only [trClean2]
  rw [storedStates_encTrGen r t5Opk "alice" 34 (cls 0) stA0Opk (key0Clean cls) hle, h5,
      show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]; rfl

theorem storedStates_5 {r : ProtocolSetup} (cls : Nat → Nat)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    storedStates r (trClean5 cls) = storedStatesClean5 cls := by
  have h3 : storedStates r (trClean3 cls) =
      storedStatesClean2 cls ++ [{ participant := "bob", state := stB1Clean cls }] := by
    dsimp only [trClean3]
    rw [storedStates_append_st _ r _ _
      (by simp only [setupTrace_eq_t4Opk ha hb ho, append_len, t4Opk_length, trClean2_length]; omega)]
    repeat rw [storedStates_append_non _ r _ rfl
      (by simp -failIfUnchanged only [setupTrace_eq_t4Opk ha hb ho, append_len,
            t4Opk_length, trClean2_length]; omega)]
    rw [storedStates_2 cls ha hb ho]
  have h4 : storedStates r (trClean4 cls) =
      (storedStatesClean2 cls ++ [{ participant := "bob", state := stB1Clean cls }]) ++
        [{ participant := "alice", state := stA2_0Clean }] := by
    dsimp only [trClean4, aliceTrOpk, aliceTrOpt]
    rw [storedStates_append_st _ r _ _
      (by simp only [setupTrace_eq_t4Opk ha hb ho, append_len, t4Opk_length, trClean3_length]; omega)]
    repeat rw [storedStates_append_non _ r _ rfl
      (by simp -failIfUnchanged only [setupTrace_eq_t4Opk ha hb ho, append_len,
            t4Opk_length, trClean3_length]; omega)]
    rw [h3, show aliceOutOpt (trClean3 cls) ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) =
          o2Clean from aliceOutOpk_trClean3_eq cls,
        show rnd ((trClean3 cls).length + 2) 32 = dhsA2Clean by rw [trClean3_length]; rfl]; rfl
  have hle4 : (setupTrace r).length ≤ (trClean4 cls).length := by
    rw [setupTrace_eq_t4Opk ha hb ho, t4Opk_length, trClean4_length]; decide
  dsimp only [trClean5]
  rw [storedStates_encTrGen r (trClean4 cls) "alice" 60 (cls 1) stA2_0Clean (key1Clean cls) hle4,
      h4, show rnd ((trClean4 cls).length + 1) (cls 1) = coins1Clean cls by rw [trClean4_length]; rfl]; rfl

def storedSecretsOpk : List Bytes :=
  [DY.Comparse.serialize ({ participant := "alice", state := { kind := .identity, sk := ikA } } :
     DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .identity, sk := ikB } } :
     DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .signedPrekey, sk := spkB } } :
     DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .pqPrekey, sk := pqskB } } :
     DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize ({ participant := "bob", state := { kind := .oneTimePrekey, sk := opkB } } :
     DY.PersistentLocalState.LocalState PQXDHState)]

local macro "reduce_setupSent" : tactic =>
  `(tactic| repeat (first | rw [setupSent_at_append_net] | rw [setupSent_at_append_non _ _ rfl]))
local macro "reduce_newRandoms" : tactic =>
  `(tactic| repeat (first | rw [newRandoms_nil_append_rnd] | rw [newRandoms_nil_append_non _ _ rfl]))
local macro "reduce_storedSecrets" : tactic =>
  `(tactic| repeat (first | rw [storedSecrets_append_st] | rw [storedSecrets_append_non _ _ rfl]))

theorem setupPublic_eqs {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    setupPublic r 0 = dhPk ikA ∧ setupPublic r 2 = dhPk ikB ∧ setupPublic r 4 = dhPk spkB ∧
    setupPublic r 6 = kemPk pqskB ∧ setupPublic r 8 = dhPk opkB := by
  obtain ⟨ht1, ht2, ht3, ht4, _, _, _, _, _, _, _, _, _, _⟩ := t4_entry_facts
  have hnil : ((newIndices Trace.nil Trace.nil).filterMap fun i => (Trace.nil : ExecTrace).getMessageSentAt i) = [] := by
    unfold newIndices; rw [DY.Trace.length_eq_1]; rfl
  have hsent : setupSent r =
      [dhPk ikA, DY.Signature.vk ikA, dhPk ikB, DY.Signature.vk ikB,
       dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
       kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)),
       dhPk opkB] := by
    unfold setupSent; rw [setupTrace_eq_t4Opk ha hb ho]
    dsimp only [t4Opk, genOneTimePrekeyTr]; reduce_setupSent
    rw [t4_length, ht4]; dsimp only [genPQPrekeyTr]; reduce_setupSent
    rw [t3_length, ht3]; dsimp only [genSignedPrekeyTr]; reduce_setupSent
    rw [t2_length, ht2]; dsimp only [registerIdentityTr]; reduce_setupSent
    rw [t1_length, ht1]; dsimp only [registerIdentityTr]; reduce_setupSent
    rw [hnil, DY.Trace.length_eq_1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold setupPublic; rw [hsent]; rfl)

theorem setupSecret_eqs {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) :
    setupSecret r 0 = ikA ∧ setupSecret r 1 = ikB ∧ setupSecret r 2 = spkB ∧
    setupSecret r 4 = pqskB ∧ setupSecret r 6 = opkB := by
  obtain ⟨ht1, ht2, ht3, ht4, _, _, _, _, _, _, _, _, _, _⟩ := t4_entry_facts
  have hnil : DY.Libsignal.Composed.Refinement.newRandoms Trace.nil Trace.nil = [] := by
    unfold DY.Libsignal.Composed.Refinement.newRandoms newIndices; rw [DY.Trace.length_eq_1]; rfl
  have hrnds : setupRandoms r = [ikA, ikB, spkB, spkNonce, pqskB, pqNonce, opkB] := by
    unfold setupRandoms; rw [setupTrace_eq_t4Opk ha hb ho]
    dsimp only [t4Opk, genOneTimePrekeyTr]; reduce_newRandoms
    rw [t4_length, ht4]; dsimp only [genPQPrekeyTr]; reduce_newRandoms; simp only [append_len, t3_length]
    rw [ht3]; dsimp only [genSignedPrekeyTr]; reduce_newRandoms; simp only [append_len, t2_length]
    rw [ht2]; dsimp only [registerIdentityTr]; reduce_newRandoms
    rw [t1_length, ht1]; dsimp only [registerIdentityTr]; reduce_newRandoms
    rw [hnil, DY.Trace.length_eq_1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold setupSecret; rw [hrnds]; rfl)

theorem storedSecrets_2 (cls : Nat → Nat) : storedSecrets (trClean2 cls) = storedSecretsOpk := by
  obtain ⟨ht1, ht2, ht3, ht4, _, _, _, _, _, _, _, _, _, _⟩ := t4_entry_facts
  have hnil : storedSecrets Trace.nil = [] := by unfold storedSecrets; rw [DY.Trace.length_eq_1]; rfl
  dsimp only [trClean2]; rw [storedSecrets_encTrGen]
  dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]; reduce_storedSecrets
  dsimp only [t4Opk, genOneTimePrekeyTr]; reduce_storedSecrets
  rw [t4_length, ht4]; dsimp only [genPQPrekeyTr]; reduce_storedSecrets
  rw [t3_length, ht3]; dsimp only [genSignedPrekeyTr]; reduce_storedSecrets
  rw [t2_length, ht2]; dsimp only [registerIdentityTr]; reduce_storedSecrets
  rw [t1_length, ht1]; dsimp only [registerIdentityTr]; reduce_storedSecrets
  rw [hnil, DY.Trace.length_eq_1]; rfl

theorem storedSecrets_5 (cls : Nat → Nat) : storedSecrets (trClean5 cls) = storedSecretsOpk := by
  dsimp only [trClean5]; rw [storedSecrets_encTrGen]
  dsimp only [trClean4, aliceTrOpk, aliceTrOpt]; reduce_storedSecrets
  dsimp only [trClean3]; reduce_storedSecrets; exact storedSecrets_2 cls

def bobCtx2 : TrialCtx :=
  { peerIk := serializedIk (dhPk ikA), myIk := serializedIk (dhPk ikB),
    extra := [keysOpk.rk, keysOpk.ck, keysOpk.pqr, stA0Opk.cks, (kdfCk stA0Opk.cks).1],
    ownSalts := [key0Opk], seed? := some (kdfCk stA0Opk.cks).2 }

def bobCtx5 : TrialCtx :=
  { peerIk := serializedIk (dhPk ikA), myIk := serializedIk (dhPk ikB),
    extra := [keys2Clean.rk, keys2Clean.ck, keys2Clean.pqr, stA2_0Clean.cks, (kdfCk stA2_0Clean.cks).1],
    ownSalts := [key1Opk], seed? := some (kdfCk stA2_0Clean.cks).2 }

private theorem bobTrials_opk_gen {r : ProtocolSetup} {tr : ExecTrace}
    {p : DY.Libsignal.PQXDH.Refinement.PreKeyFields} {x : PreKeyRep}
    {keys : HandshakeKeys} {stA : TRState} {coins key pqm pt keyOut : Bytes}
    {ekIdx ctIdx : Nat} {dhsA : Bytes}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true)
    (hopkId : r.opkId = 3#32)
    (hpkId : p.preKeyId = some 3#32) (hspqrIdx : DY.Libsignal.PQXDH.Refinement.preKeySpqrIndex p = 1)
    (hct_eq : x.ct = (DY.PQKem.kemEncap (kemPk pqskB) (rnd ctIdx 32)).1)
    (hek_eq : x.ek = dhPk (rnd ekIdx 32))
    (hkeys_def : keys = (aliceAgreement ikA (rnd ekIdx 32) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) (some (dhPk opkB)) (rnd ctIdx 32)).2)
    (hcks_eq : stA.cks = (createChain keys.rk (dhPk spkB) dhsA).2)
    (hdhs_eq : (encSig stA coins key pt).ratchetKey = dhPk dhsA)
    (hcnt : (encSig stA coins key pt).counter = 0)
    (hpqm : (encSig stA coins key pt).pqRatchet = pqm)
    (hrecv : spqrRecv (spqrInit keys.pqr spqrB2A) pqm 1 =
      some (recvSt (spqrInit keys.pqr spqrB2A) pqm, keyOut)) :
    bobTrials r tr p x (encSig stA coins key pt) = [] ∨
    bobTrials r tr p x (encSig stA coins key pt) =
      [{ peerIk := serializedIk (dhPk ikA), myIk := serializedIk (dhPk ikB),
         extra := [keys.rk, keys.ck, keys.pqr, stA.cks, (kdfCk stA.cks).1],
         ownSalts := [keyOut], seed? := some (kdfCk stA.cks).2 }] := by
  obtain ⟨hp0, hp2, _, _, _⟩ := setupPublic_eqs ha hb ho
  obtain ⟨_, hs1, hs2, hs4, hs6⟩ := setupSecret_eqs ha hb ho
  unfold bobTrials; rw [hpkId, hspqrIdx, ho, hopkId]
  simp only [BEq.rfl, Bool.true_and, ↓reduceIte]
  split
  · exact Or.inl rfl
  · right
    dsimp only [ProtocolSetup.ikAPubTerm, ProtocolSetup.ikBPubTerm, ProtocolSetup.ikBSecTerm,
      ProtocolSetup.spkSecTerm, ProtocolSetup.pqskSecTerm, ProtocolSetup.opkSecTerm]
    rw [hp0, hp2, hs1, hs2, hs4, hs6]
    have hss : (errToOption (DY.PQKem.kemDecap pqskB x.ct)).getD (DY.PQKem.kemRejKey pqskB x.ct) =
        (DY.PQKem.kemEncap (kemPk pqskB) (rnd ctIdx 32)).2 := by rw [hct_eq, kemDecap_kemEncap]; rfl
    have hkeys : pqxdhKdf (pqxdhIkm (agree (dhPk ikA) spkB) (agree (dhPk (rnd ekIdx 32)) ikB)
        (agree (dhPk (rnd ekIdx 32)) spkB) (Option.map (agree (dhPk (rnd ekIdx 32))) (some opkB))
        (DY.PQKem.kemEncap (kemPk pqskB) (rnd ctIdx 32)).2) = keys := by
      rw [hkeys_def]; dsimp only [aliceAgreement, Option.map]
      rw [agree_comm ikA spkB, agree_comm (rnd ekIdx 32) ikB, agree_comm (rnd ekIdx 32) spkB,
          agree_comm (rnd ekIdx 32) opkB]
    have hc : (createChain keys.rk (encSig stA coins key pt).ratchetKey spkB).2 = stA.cks := by
      rw [hdhs_eq, hcks_eq, createChain_comm keys.rk dhsA spkB]
    rw [hss, hek_eq, hkeys, hc, hcnt, hpqm]
    dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]; rw [hrecv]; rfl

theorem bobTrials_2 {r : ProtocolSetup} (cls : Nat → Nat) (tr : DY.ExecTrace)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) (hopkId : r.opkId = 3#32) :
    bobTrials r tr p2 (cleanPreKeyRep cls 2) (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean) = [] ∨
    bobTrials r tr p2 (cleanPreKeyRep cls 2) (encSig stA0Opk (coins0Clean cls) (key0Clean cls) pt0Clean) = [bobCtx2] :=
  bobTrials_opk_gen (ekIdx := 26) (ctIdx := 27) (dhsA := dhsAOpk) ha hb ho hopkId
    p2_fields_base.2.1 p2_fields_base.2.2.2.2.2.2.2.1
    (by dsimp only [cleanPreKeyRep, oOpk, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, aliceAgreement]
        rw [t4Opk_length]; rfl)
    (by dsimp only [cleanPreKeyRep, oOpk, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
        rw [t4Opk_length]; rfl)
    (by dsimp only [keysOpk, oOpk, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
        rw [t4Opk_length]; rfl)
    rfl rfl rfl rfl
    ((spqrRecv_init_b2a_1 keysOpk.pqr (pqm0Clean cls) (bytesToLiteral_spqrSendMsg _ _)).trans
      (congrArg (fun k => some (_, k)) spqrChainKey_keysOpk_eq))

theorem bobTrials_5 {r : ProtocolSetup} (cls : Nat → Nat) (tr : DY.ExecTrace)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = true) (hopkId : r.opkId = 3#32) :
    bobTrials r tr p5 (cleanPreKeyRep cls 5) (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean) = [] ∨
    bobTrials r tr p5 (cleanPreKeyRep cls 5) (encSig stA2_0Clean (coins1Clean cls) (key1Clean cls) pt1Clean) = [bobCtx5] :=
  bobTrials_opk_gen (ekIdx := 52) (ctIdx := 53) (dhsA := dhsA2Clean) ha hb ho hopkId
    p5_fields_base.2.1 p5_fields_base.2.2.2.2.2.2.2.1
    (by dsimp only [cleanPreKeyRep, o2Clean, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, aliceAgreement]
        rw [t7Opk_length]; rfl)
    (by dsimp only [cleanPreKeyRep, o2Clean, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
        rw [t7Opk_length]; rfl)
    (by dsimp only [keys2Clean, o2Clean, aliceOutOpk,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
        rw [t7Opk_length]; rfl)
    rfl rfl rfl rfl
    (spqrRecv_init_b2a_1 keys2Clean.pqr (pqm1Clean cls) (bytesToLiteral_spqrSendMsg _ _))

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
