/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Tests.Nonvacuity.SetupTrace
public import Symbolic.Tests.Nonvacuity.HonestHandshakeWithoutOpk
public import Symbolic.Tests.Nonvacuity.HonestHandshakeWithOpk
public import Symbolic.Tests.Nonvacuity.HonestSession
public import Symbolic.Tests.Nonvacuity.ExposedSession
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import

/-!
# Execution and Reachability of Nonvacuity Example Traces

Proves that each example protocol trace in `Symbolic.Tests.Nonvacuity` runs to completion without
aborting and is reachable in `DY.Libsignal.Composed.reachability`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Nonvacuity

open Symbolic.Tests.Nonvacuity (keySetupTrace honestHandshakeWithoutOpkTrace
  honestHandshakeWithOpkTrace honestSessionTrace exposedSessionTrace setupTrace_reachable)
open Symbolic.Proofs.DyWP.ComposedWP (at?_mono isCanonicalKey_dhPk nil_len
  someEventB_append_false someEventB_append_non someEventB_nil x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (coins0 dhsA ikA ikB key0 keys1 kh1 m0 mh1 o1 pqm0 pqskB recv8 seedB0 seedB0_eq spkB stA0 stB00 t1
   t1_eq t1_length t2 t2_bobId_at t2_eq t2_length t3 t3_bobId_at t3_eq t3_length t4 t4_eq t4_facts
   t4_length t4Opk_runs t5 t5_length t5_runs t5Opk_runs t6 t6_length t6_reach t6_runs t6Opk_runs t7_runs
   t7Opk_runs t8_runs t9_runs t10_runs t11 t11_reach t11_runs t12_runs t13_runs t14_runs t15_runs wTr
   wTr_reach wTrOpk wTrOpk_reach)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.bind Runs.bobStart
  Runs.genPQPrekey Runs.genSignedPrekey Runs.pure Runs.receiveMessage Runs.registerIdentity StP StT
  aliceTr aliceTrOpt aliceTrOpt_le bobSt0 bobStart_reachable bobAgreement_honest dec_ok encMsg
  encSig encTr encTr_le encTr_msg_at encTr_pq_at genPQPrekeyTr genSignedPrekeyTr mac_ok
  parse_encMsg ratchetState reach_of_runs recvSt registerIdentityTr rnd runs_cast skipTr_zero)

open DY
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (registerIdentity genSignedPrekey genPQPrekey)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (ProtocolSetup setupTrace)
open DY.Libsignal.TripleRatchet (RecvChain TRState kdfCk setRecvChain spqrB2A maxReceiverChains)

/-! ## Shared prekey setup -/

private theorem hle_of_runs {α : Type} {x : Traceful α} {tr tr' : ExecTrace} {a : α}
    (h : Runs x tr a tr') : tr ≤ tr' := h.2 ▸ (x.run tr).2.property

private theorem runs_step1 : Runs (registerIdentity "alice") Trace.nil 4 t1 :=
  runs_cast (Runs.registerIdentity (by unfold DY.Libsignal.PQXDH.isRegisteredB; rw [someEventB_nil]; rfl))
    (by rw [nil_len]) t1_eq.symm

private theorem runs_step2 : Runs (registerIdentity "bob") t1 9 t2 :=
  runs_cast (Runs.registerIdentity (by
      unfold DY.Libsignal.PQXDH.isRegisteredB; rw [t1_eq]; dsimp only [registerIdentityTr]
      rw [someEventB_append_non _ _ _ rfl (someEventB_append_non _ _ _ rfl
        (someEventB_append_non _ _ _ rfl (someEventB_append_false _ _ _ rfl
          (someEventB_append_non _ _ _ rfl (someEventB_nil _)))))]
      rfl))
    (by rw [t1_length]) t2_eq.symm

private theorem runs_step3 : Runs (genSignedPrekey "bob" 9) t2 13 t3 :=
  runs_cast (Runs.genSignedPrekey t2_bobId_at) (by rw [t2_length]) t3_eq.symm

private theorem runs_step4 : Runs (genPQPrekey "bob" 9) t3 19 t4 :=
  runs_cast (Runs.genPQPrekey t3_bobId_at) (by rw [t3_length]) t4_eq.symm

local macro "step_bind" h:term : tactic =>
  `(tactic| (refine Runs.bind $h ?_; try dsimp only [Nat.reduceSub, Nat.reduceAdd]))

local macro "step_setup" : tactic =>
  `(tactic| (refine (?_ : Runs _ Trace.nil () _).2
             step_bind runs_step1; step_bind runs_step2; step_bind runs_step3; step_bind runs_step4))

private def defaultSetupRecords : ProtocolSetup where
  alice := "alice"; bob := "bob"; withOpk := false
  regIdA := 0; regIdB := 0; spkId := 0; kpkId := 0; opkId := 0
  kyberSecB := []; fresh := fun _ _ => []; opaqueBytes := fun _ => []

theorem keySetupTrace_eq : keySetupTrace = t4 := by
  unfold keySetupTrace DY.Libsignal.Composed.Refinement.setupAct; step_setup; exact Runs.pure () _

theorem keySetupTrace_reachable : keySetupTrace.Reachable reachability :=
  setupTrace_reachable defaultSetupRecords

/-! ## Handshake and session traces -/

abbrev dhsB0 : Bytes := rnd 38 32
@[expose] def stB0NoOpk' : TRState := (ratchetState stB00 (dhPk dhsA) dhsB0).1
@[expose] def cBNoOpk : RecvChain := (ratchetState stB00 (dhPk dhsA) dhsB0).2
@[expose] def cBNoOpk' : RecvChain :=
  { cBNoOpk with chainKey := (kdfCk cBNoOpk.chainKey).1, index := 1 }
@[expose] def stB1NoOpk : TRState :=
  { stB0NoOpk' with
      recv := [cBNoOpk']
      spqr := recvSt (DY.Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

/-- Explicit 47-entry trace after `Composed.bobStart` accepts message 0 directly on `t6`. -/
@[expose] def tHandshakeNoOpk : ExecTrace :=
  let tr1 := (t6.append (RndE 32)).append (NetE key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB0)))).append
      (EvT (.HonestDH (stB0NoOpk'.sessionInfo "bob") dhsB0 0))).append
      (EvC (.HandshakeSession (stB0NoOpk'.sessionInfo "bob") 40))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (stB0NoOpk'.sessionInfo "bob") .receiver seedB0 key0 0 2 46))).append
    (StT "bob" stB1NoOpk)

private theorem tHandshakeNoOpk_bobStart_runs :
    Runs (bobStart "bob" "alice" kh1 1 mh1 33 1) t6 46 tHandshakeNoOpk := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have h56 : t5 ≤ t6 := encTr_le _ _ _ _ _
  have h46 : t4 ≤ t6 := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h56
  have hset : setRecvChain stB0NoOpk'.recv cBNoOpk' = [cBNoOpk'] := by
    simp [setRecvChain, stB0NoOpk', ratchetState, cBNoOpk', cBNoOpk, stB00, bobSt0, maxReceiverChains]
  exact runs_cast (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1) (msg := encSig stA0 coins0 key0 m0)
    (t := encMsg stA0 coins0 key0 m0) (st' := stB0NoOpk') (c := cBNoOpk) (c' := cBNoOpk')
    (seed := seedB0) (pq := key0) (m := m0)
    (at?_mono h46 hb9) (at?_mono h46 hs13) (at?_mono h46 hp19) rfl (at?_mono h46 ha1)
    (at?_mono h56 (by dsimp only [t5, aliceTr, aliceTrOpt]; dy_at [t4_length, mh1]))
    (at?_mono h56 (by dsimp only [t5, aliceTr, aliceTrOpt]; dy_at [t4_length, mh1])) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    (encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length]; rfl))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [t6_length]; rfl) rfl recv8
    (at?_mono (by dy_le) (encTr_pq_at t5 "alice" 30 stA0 key0 key0 (by rw [t5_length]; rfl) (by rw [t5_length])))
    (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stB1NoOpk) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, t6_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [tHandshakeNoOpk]; simp only [dylean_trace_simps, t6_length]; rfl)

theorem honestHandshakeWithoutOpkTrace_eq : honestHandshakeWithoutOpkTrace = tHandshakeNoOpk := by
  unfold honestHandshakeWithoutOpkTrace; step_setup
  step_bind t5_runs; step_bind t6_runs
  exact Runs.bind tHandshakeNoOpk_bobStart_runs (Runs.pure () _)

theorem honestHandshakeWithoutOpkTrace_reachable :
    honestHandshakeWithoutOpkTrace.Reachable reachability :=
  honestHandshakeWithoutOpkTrace_eq ▸
    reach_of_runs tHandshakeNoOpk_bobStart_runs (bobStart_reachable t6_reach)

theorem honestHandshakeWithOpkTrace_eq : honestHandshakeWithOpkTrace = wTrOpk := by
  unfold honestHandshakeWithOpkTrace; step_setup
  step_bind t4Opk_runs; step_bind t5Opk_runs; step_bind t6Opk_runs
  exact Runs.bind t7Opk_runs (Runs.pure () _)

theorem honestHandshakeWithOpkTrace_reachable :
    honestHandshakeWithOpkTrace.Reachable reachability :=
  honestHandshakeWithOpkTrace_eq ▸ wTrOpk_reach

local macro "step_to_t11" : tactic =>
  `(tactic| (step_bind t5_runs; step_bind t6_runs; step_bind t7_runs; step_bind t8_runs
             step_bind t9_runs; step_bind t10_runs; step_bind t11_runs))

theorem honestSessionTrace_eq : honestSessionTrace = t11 := by
  unfold honestSessionTrace; step_setup; step_to_t11; exact Runs.pure () _

theorem honestSessionTrace_reachable : honestSessionTrace.Reachable reachability :=
  honestSessionTrace_eq ▸ t11_reach

private theorem runs_recv_spkBPk : Runs (Network.receiveMessage 14) t11 (dhPk spkB) t11 := by
  have hle : t4 ≤ t11 :=
    Trace.le_trans _ _ _ (hle_of_runs t5_runs) (Trace.le_trans _ _ _ (hle_of_runs t6_runs)
      (Trace.le_trans _ _ _ (hle_of_runs t7_runs) (Trace.le_trans _ _ _ (hle_of_runs t8_runs)
        (Trace.le_trans _ _ _ (hle_of_runs t9_runs)
          (Trace.le_trans _ _ _ (hle_of_runs t10_runs) (hle_of_runs t11_runs))))))
  exact Runs.receiveMessage (at?_mono hle t4_facts.2.2.2.2.2.1)

theorem exposedSessionTrace_eq : exposedSessionTrace = wTr := by
  unfold exposedSessionTrace; step_setup; step_to_t11
  step_bind runs_recv_spkBPk; step_bind t12_runs; step_bind t13_runs; step_bind t14_runs
  exact Runs.bind t15_runs (Runs.pure () _)

theorem exposedSessionTrace_reachable : exposedSessionTrace.Reachable reachability :=
  exposedSessionTrace_eq ▸ wTr_reach

theorem nonvacuity_examples_reachable_proof :
    keySetupTrace.Reachable reachability ∧
    honestHandshakeWithoutOpkTrace.Reachable reachability ∧
    honestHandshakeWithOpkTrace.Reachable reachability ∧
    honestSessionTrace.Reachable reachability ∧
    exposedSessionTrace.Reachable reachability ∧
    (∀ r : ProtocolSetup, (setupTrace r).Reachable reachability) :=
  ⟨keySetupTrace_reachable, honestHandshakeWithoutOpkTrace_reachable,
    honestHandshakeWithOpkTrace_reachable, honestSessionTrace_reachable,
    exposedSessionTrace_reachable, setupTrace_reachable⟩

end Symbolic.Proofs.Tests.Nonvacuity
