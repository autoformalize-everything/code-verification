/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Nonvacuity -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Symbolic Steps, `GhostWF`, and `ModelRunWF` for Handshake

Constructs the 2-step prefix (`msPrefix2`) and 3-step full run (`msOf`), the pre-evaluated visible
entry lists (`visPrefix2Comp`, `visOfComp`), `mySemComp`, `GhostWF`, and `ModelRunWF`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps

open DY.Libsignal.Composed (ComposedEvent aliceStart)
open DY.Libsignal.Composed.Refinement (aliceDraws newIndices rngEntry)
open DY.ReachabilityConfig (HasStep)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_append_of_lt at?_le_some eventLogged_append_other_iff
  mkRand_inj)
open Symbolic.Swarm.CREF (b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_setupTr5 b1_EvE b1_StE b1_NetE b1_RndE)

set_option maxRecDepth 200000
unseal DY.Bytes

open DY
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet
  (TREvent RecvChain TRState kdfCk setRecvChain spqrB2A maxReceiverChains)
open DY.Libsignal.Composed (reachability bobStart)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost GhostAndSemMatchSetup Step stepIn VisEntry pubBytes kyberDecapsBytes clamp
   aliceVis bobVis bobOpkPk encDraws encSendEntry sessionHasDecrypted pendingPreKey lastSent stepView
   newRandoms exposures setupTrace runSteps runTrace randTerm GhostWF StepsWF ModelRunWF)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open CryptoVerification.E2E (pqxdhSessionParams)
open Symbolic.Swarm.CREF (compSemOf b1_setupTrace_eq b1_setupRandomsAt_eq)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrInitOf spqrChainKeyOf spqrSendStateOf spqrSendKeyOf spqrSendMsgOf spqrRecvStateOf spqrRecvKeyOf)
open Symbolic.Tests.Nonvacuity (honestHandshakeWithoutOpkTrace honestHandshakeWithOpkTrace)
open Symbolic.Proofs.Tests.Nonvacuity
  (keySetupTrace_eq tHandshakeNoOpk honestHandshakeWithoutOpkTrace_eq honestHandshakeWithOpkTrace_eq)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB dhsA o1 keys1 stA0 coins0 key0 m0 pqm0 bh1 kh1 mh1 stB00 seedB0 seedB0_eq recv8
   oOpk bhOpk khOpk mhOpk t4 t5 t6 t4Opk t5Opk t6Opk t7Opk wTrOpk t4_length t5_length t6_length
   t4Opk_length t5Opk_length t6Opk_length t4_reach t4Opk_reach t4Opk_runs t5_runs t5Opk_runs t6_runs
   t6Opk_runs t7Opk_runs t5_aliceDone_at t5_handshakeSessionA_at t5_stA0_at t5Opk_aliceDone_at
   t5Opk_handshakeSessionA_at t5Opk_stA0Opk_at)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs bobSt0 bobAgreement_honest encSig encMsg parse_encMsg ratchetState recvSt mac_ok dec_ok rnd
   aliceTr aliceTrOpt encTr skipTr StP EvP EvT EvC RndE NetE StT)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs
  (modelRunWF_of_append ghostWF_of_append)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness
  (myParams myInterp mySigBytes freshBytes pt0 myKyberPubBytes mkRecords mkRecords_wf
   mkRecords_opaqueBytes_6 padSendCoins padCompSemOf mySem mySem_compat)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
  (tsM0 tsC0 cSend0 mkRecords_opaque5 mkRecords_opaque7)

/-! ## Concrete `Step` Sequences, `Ghost`, and `GhostAndSemMatchSetup` -/

@[expose] def m0Of (withOpk : Bool) : Step :=
  .aliceStart "alice" "bob" 4 6 (if withOpk then bhOpk else bh1)

@[expose] def m1Of (withOpk : Bool) : Step :=
  if withOpk then .messageEncrypt "alice" 34 32 37
  else .messageEncrypt "alice" 30 32 33

@[expose] def m2Of (withOpk : Bool) : Step :=
  if withOpk then .bobStart "bob" "alice" khOpk 1 mhOpk 37 1
  else .bobStart "bob" "alice" kh1 1 mh1 33 1

@[expose] def msPrefix2 (withOpk : Bool) : List Step := [m0Of withOpk, m1Of withOpk]
@[expose] def msOf (withOpk : Bool) : List Step := [m0Of withOpk, m1Of withOpk, m2Of withOpk]

@[expose] def ghostOf (withOpk : Bool) : Ghost where
  σ := fun ts len =>
    if len == 32 then
      if ts == tsM0 withOpk then pt0
      else if ts == tsC0 withOpk then cSend0.take 32
      else freshBytes ts len
    else freshBytes ts len
  addr := fun _ => ((pqxdhSessionParams myParams).sendAddrs .A).getD []

theorem ghostOf_compat (withOpk : Bool) :
    GhostAndSemMatchSetup myInterp (mkRecords withOpk) (mySem withOpk) (ghostOf withOpk) := by
  apply mySem_compat
  rw [b1_setupRandomsAt_eq (mkRecords withOpk) (mkRecords_wf withOpk).1]
  cases withOpk <;> decide

@[expose] def mySemComp (withOpk : Bool) : OpaqueSymbolSemantics where
  init := spqrInitOf myInterp
  chainKey := spqrChainKeyOf myInterp
  sendState := fun st c => spqrSendStateOf myInterp st (padSendCoins c)
  sendKey := fun st c => spqrSendKeyOf myInterp st (padSendCoins c)
  sendMsg := fun st c => spqrSendMsgOf myInterp st (padSendCoins c)
  recvState := spqrRecvStateOf myInterp
  recvKey := spqrRecvKeyOf myInterp
  kemPk := fun sk =>
    if sk = freshBytes 16 64 then myKyberPubBytes else 0xFF#8 :: sk
  kemDecap := fun _ ct => (kyberDecapsBytes myInterp (mkRecords withOpk) ct).getD []
  vk := fun sk => pubBytes myInterp (clamp sk)
  sign := fun _ _ _ => mySigBytes

theorem mySem_eq_comp (withOpk : Bool) : mySem withOpk = mySemComp withOpk := by
  have h5 := mkRecords_opaque5 withOpk
  have h6 := mkRecords_opaqueBytes_6 withOpk
  have h7 := mkRecords_opaque7 withOpk
  cases withOpk <;>
    (unfold mySem padCompSemOf compSemOf mySemComp
     dsimp only
     congr 1
     · funext sk; rw [h6]; rfl
     · funext sk nonce msg
       rw [h5, h7]
       split <;> try rfl
       split <;> rfl)

/-! ## `runTrace` Equations, `stepView`, `ModelRunWF`, and `GhostWF` -/

private theorem stepIn_next_eq (c : DY.ReachabilityConfig) [i : HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (i.pf_step x).symm

private theorem stepIn_isSome_eq (c : DY.ReachabilityConfig) [i : HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => ((s.2.run tr).1).isSome) (i.pf_step x).symm

private theorem stepIn_preCond_iff (c : DY.ReachabilityConfig) [i : HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    reachability.PreCond (stepIn c x) tr ↔ c.PreCond x tr :=
  (i.pf_pre x tr).symm.to_iff

theorem setupTrace_false_eq : setupTrace (mkRecords false) = t4 := keySetupTrace_eq

theorem setupTrace_true_eq : setupTrace (mkRecords true) = t4Opk := by
  have ht4 : b1_setupTr4 "alice" "bob" = t4 := by
    have h := (b1_setupTrace_eq (mkRecords false) (mkRecords_wf false).1).symm.trans setupTrace_false_eq
    simpa [mkRecords] using h
  have hlen4 : (b1_setupTr4 "alice" "bob").length = 22 := by
    rw [ht4, t4_length]
  rw [b1_setupTrace_eq (mkRecords true) (mkRecords_wf true).1]
  dsimp only [mkRecords, ↓reduceIte]
  rw [← t4Opk_runs.2, ← ht4]
  unfold DY.Libsignal.PQXDH.genOneTimePrekey b1_setupTr5
  simp only [DY.Random.genRand_eq_1, DY.ProtocolEvent.logEvent_eq_1, DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1,
    DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure, hlen4]
  rfl

private abbrev dhsB0 : Bytes := rnd 38 32
private def stB0NoOpk' : TRState := (ratchetState stB00 (dhPk dhsA) dhsB0).1
private def cBNoOpk : RecvChain := (ratchetState stB00 (dhPk dhsA) dhsB0).2
private def cBNoOpk' : RecvChain :=
  { cBNoOpk with chainKey := (kdfCk cBNoOpk.chainKey).1, index := 1 }
private def stB1NoOpk : TRState :=
  { stB0NoOpk' with
      recv := [cBNoOpk']
      spqr := recvSt (DY.Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

local macro "at_app_n" n:num : tactic =>
  `(tactic| (
    iterate $n
      refine at?_le_some (DY.Trace.append_le _ _) ?_
    convert DY.Trace.at?_append _ _ using 2
    repeat rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    try rw [DY.Trace.length_eq_1]
    try rw [t4_length]
    try rw [t5_length]
    try rfl))

private theorem tHandshakeNoOpk_bobStart_runs :
    Runs (bobStart "bob" "alice" kh1 1 mh1 33 1) t6 46 tHandshakeNoOpk := by
  have hset : setRecvChain stB0NoOpk'.recv cBNoOpk' = [cBNoOpk'] := by
    simp [setRecvChain, stB0NoOpk', ratchetState, cBNoOpk', cBNoOpk, stB00, bobSt0, maxReceiverChains]
  have hrs : ratchetState (bobSt0 "alice" ikB spkB (dhPk ikA) keys1 (encSig stA0 coins0 key0 m0))
      (encSig stA0 coins0 key0 m0).ratchetKey (rnd t6.length 32) = (stB0NoOpk', cBNoOpk) := by rw [t6_length]; rfl
  have hle_of : ∀ {α : Type} {x : Traceful α} {tr tr' : ExecTrace} {a : α}, Runs x tr a tr' → tr ≤ tr' :=
    fun h => h.2 ▸ (DY.Traceful.run _ _).2.property
  have hle56 : t5 ≤ t6 := hle_of t6_runs
  have hle46 : t4 ≤ t6 := DY.Trace.le_trans _ _ _ (hle_of t5_runs) hle56
  have ht4 : t4 = b1_setupTr4 "alice" "bob" := by
    simpa [mkRecords] using setupTrace_false_eq.symm.trans (b1_setupTrace_eq (mkRecords false) (mkRecords_wf false).1)
  have ht4_at : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat) (e : E),
      ((b1_setupTr4 "alice" "bob").at? i : Option E) = some e → (t6.at? i : Option E) = some e :=
    fun _ _ h => at?_le_some hle46 (ht4 ▸ h)
  have hik : t6.at? kh1.ik = some (StP "bob" { kind := .identity, sk := ikB }) :=
    ht4_at 9 _ (by unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1; at_app_n 12)
  have hspk : t6.at? kh1.spk = some (StP "bob" { kind := .signedPrekey, sk := spkB }) :=
    ht4_at 13 _ (by unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1; at_app_n 8)
  have hpqk : t6.at? kh1.pqspk = some (StP "bob" { kind := .pqPrekey, sk := pqskB }) :=
    ht4_at 19 _ (by unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1; at_app_n 2)
  have hreg : t6.at? 1 = some (EvP (.IdentityRegistered "alice" (dhPk ikA) (DY.Signature.vk ikA) true)) :=
    ht4_at 1 _ (by unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1; at_app_n 20)
  have hek : t6.at? mh1.ek = some (NetE o1.ek) :=
    at?_le_some hle56 (by change t5.at? 25 = _; unfold t5 aliceTr aliceTrOpt; dsimp only; at_app_n 5)
  have hct : t6.at? mh1.ct = some (NetE o1.ct) :=
    at?_le_some hle56 (by change t5.at? 26 = _; unfold t5 aliceTr aliceTrOpt; dsimp only; at_app_n 4)
  have hcan : DY.Libsignal.PQXDH.isCanonicalKey o1.ek = true :=
    Symbolic.Proofs.DyWP.ComposedWP.isCanonicalKey_dhPk _
  have hmsg : t6.at? mh1.msg = some (NetE (encMsg stA0 coins0 key0 m0)) := by
    change t6.at? 37 = _; unfold t6 encTr; dsimp only; rw [t5_length]; at_app_n 0
  have hpq : ((t6.append (RndE 32)).append (NetE key0)).at? 33 = some (NetE key0) := by
    iterate 2 refine at?_le_some (DY.Trace.append_le _ _) ?_
    unfold t6 encTr; dsimp only; rw [t5_length]; at_app_n 4
  have hbs := Runs.bobStart (keys := keys1) (msg := encSig stA0 coins0 key0 m0) (t := encMsg stA0 coins0 key0 m0)
    (st' := stB0NoOpk') (c := cBNoOpk) (c' := cBNoOpk') (seed := seedB0) (pq := key0) (m := m0)
    hik hspk hpqk rfl hreg hek hct hcan
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    hmsg (parse_encMsg _ _ _ _) rfl (Symbolic.Proofs.DyWP.ComposedWP.x25519LowOrder_dhPk dhsA)
    hrs rfl recv8 hpq (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stB1NoOpk) (by rw [hset]; rfl)
  dsimp -failIfUnchanged only [Symbolic.Proofs.Tests.Shared.Composed.Runs.bobStartGoal,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.bobOutOpt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.bobOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.bobOutOpt] at hbs
  rw [show ((t6.append (RndE 32)).append (NetE key0)).length = 40 by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, t6_length],
    show ∀ (tr : ExecTrace) (n : Nat), skipTr tr (stB0NoOpk'.sessionInfo "bob")
      (encSig stA0 coins0 key0 m0).ratchetKey cBNoOpk n (encSig stA0 coins0 key0 m0).counter = tr from
      fun tr _ => by change ((Pure.pure () : Traceful Unit).run tr).2.val = tr; rw [DY.Traceful.run_pure]] at hbs
  let tr5 := (((((t6.append (RndE 32)).append (NetE key0)).append
    (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsB0)))).append
      (EvT (.HonestDH (stB0NoOpk'.sessionInfo "bob") dhsB0 0))).append
      (EvC (.HandshakeSession (stB0NoOpk'.sessionInfo "bob") 40))
  change Runs (bobStart "bob" "alice" kh1 1 mh1 33 1) t6 (tr5.length + 2)
    (((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
      (EvT (.MessageKey (stB0NoOpk'.sessionInfo "bob") .receiver seedB0 key0 0 2
        (tr5.length + 0 + 2)))).append (StT "bob" stB1NoOpk)) at hbs
  rwa [show tr5.length = 44 by simp [tr5, DY.Trace.append_eq_1, DY.Trace.length_eq_2, t6_length]] at hbs

theorem m0_next_false : (m0Of false).next t4 = t5 := (stepIn_next_eq aliceStart.reachability ("alice", "bob", 4, 6, bh1) t4).trans t5_runs.2
theorem m0_next_true : (m0Of true).next t4Opk = t5Opk := (stepIn_next_eq aliceStart.reachability ("alice", "bob", 4, 6, bhOpk) t4Opk).trans t5Opk_runs.2
theorem m1_next_false : (m1Of false).next t5 = t6 := (stepIn_next_eq _ _ _).trans t6_runs.2
theorem m1_next_true : (m1Of true).next t5Opk = t6Opk := (stepIn_next_eq _ _ _).trans t6Opk_runs.2
theorem m2_next_false : (m2Of false).next t6 = tHandshakeNoOpk := (stepIn_next_eq _ _ _).trans tHandshakeNoOpk_bobStart_runs.2
theorem m2_next_true : (m2Of true).next t6Opk = t7Opk := (stepIn_next_eq _ _ _).trans t7Opk_runs.2

theorem m0_ok_false : (m0Of false).ok t4 = true := (stepIn_isSome_eq aliceStart.reachability ("alice", "bob", 4, 6, bh1) t4).trans (congrArg Option.isSome t5_runs.1)
theorem m0_ok_true : (m0Of true).ok t4Opk = true := (stepIn_isSome_eq aliceStart.reachability ("alice", "bob", 4, 6, bhOpk) t4Opk).trans (congrArg Option.isSome t5Opk_runs.1)
theorem m1_ok_false : (m1Of false).ok t5 = true := (stepIn_isSome_eq _ _ _).trans (congrArg Option.isSome t6_runs.1)
theorem m1_ok_true : (m1Of true).ok t5Opk = true := (stepIn_isSome_eq _ _ _).trans (congrArg Option.isSome t6Opk_runs.1)
theorem m2_ok_false : (m2Of false).ok t6 = true := (stepIn_isSome_eq _ _ _).trans (congrArg Option.isSome tHandshakeNoOpk_bobStart_runs.1)
theorem m2_ok_true : (m2Of true).ok t6Opk = true := (stepIn_isSome_eq _ _ _).trans (congrArg Option.isSome t7Opk_runs.1)
theorem runTrace_msPrefix2_false : runTrace (mkRecords false) (msPrefix2 false) = t6 := by
  simp only [runTrace, msPrefix2, runSteps, setupTrace_false_eq, m0_next_false, m1_next_false]
theorem runTrace_msPrefix2_true : runTrace (mkRecords true) (msPrefix2 true) = t6Opk := by
  simp only [runTrace, msPrefix2, runSteps, setupTrace_true_eq, m0_next_true, m1_next_true]
theorem runTrace_msOf_false : runTrace (mkRecords false) (msOf false) = honestHandshakeWithoutOpkTrace := by
  rw [honestHandshakeWithoutOpkTrace_eq]
  simp only [runTrace, msOf, runSteps, setupTrace_false_eq, m0_next_false, m1_next_false, m2_next_false]
theorem runTrace_msOf_true : runTrace (mkRecords true) (msOf true) = honestHandshakeWithOpkTrace := by
  rw [honestHandshakeWithOpkTrace_eq, wTrOpk]
  simp only [runTrace, msOf, runSteps, setupTrace_true_eq, m0_next_true, m1_next_true, m2_next_true]

@[expose] def visStep (s : Step) (tr tr' : ExecTrace) (wrapped : Bool) : List VisEntry :=
  (match s with
    | .aliceStart _ _ _ _ h => aliceVis tr tr' h
    | .bobStart b _ kh _ mh _ _ => bobVis tr tr' mh (bobOpkPk b kh tr)
    | .messageEncrypt _ stateIdx .. =>
      encDraws (newRandoms tr tr') ++ encSendEntry tr tr' stateIdx wrapped
    | _ => []) ++
  exposures tr tr'

@[expose] def visEncStep (tr tr' : ExecTrace) (ek ct : DY.Bytes) : List VisEntry :=
  (encDraws (newRandoms tr tr') ++
    match lastSent tr tr' with
    | some w => [⟨.send, [ek, ct, w], .preKeySend, none⟩]
    | none => []) ++
  exposures tr tr'

private theorem sessionHasDecrypted_eq_false_of_noReceiverKey
    {tr : ExecTrace} {s : DY.Libsignal.TripleRatchet.SessionInfo} {stateIdx : Nat} (hno : ∀ s' mk pq n rIdx cIdx,
      ¬ tr.EventLogged (TREvent.MessageKey s' .receiver mk pq n rIdx cIdx)) :
    sessionHasDecrypted tr s stateIdx = false := by
  unfold sessionHasDecrypted; rw [List.any_eq_false]; intro j _; split
  · next s' mk pq n rIdx cIdx hget =>
    exfalso; simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : (tr.at? j : Option (ProtocolEvent.ExecEntryT TREvent)) with _ | ⟨⟨tev'⟩⟩ <;> simp [hat] at hget
    subst hget; exact hno s' mk pq n rIdx cIdx ⟨j, (DY.Trace.EventLoggedAt_eq_1 _ j tr).mpr hat⟩
  · simp

private theorem pendingPreKey_of_at {tr : ExecTrace} {stateIdx hsIdx pqIdx : Nat} {rest : List Nat}
    {p : Participant} {st : TRState} {a b : Participant} {ikA' ikB' spkB' pqkB' ek ct : DY.Bytes}
    {opk' : Option DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys}
    (hat : (tr.at? stateIdx : Option (PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState TRState))) = some ⟨{ participant := p, state := st }⟩)
    (hnodec : sessionHasDecrypted tr (st.sessionInfo p) stateIdx = false)
    (hrange : List.range tr.length = List.range hsIdx ++ hsIdx :: rest)
    (hnone : ((List.range hsIdx).all fun i => (tr.getEventAt ComposedEvent i).isNone) = true)
    (hhs : tr.getEventAt ComposedEvent hsIdx = some (.HandshakeSession (st.sessionInfo p) pqIdx))
    (had : tr.getEventAt PQXDHEvent pqIdx = some (.AliceDone a b ikA' ikB' spkB' pqkB' opk' ek ct keys)) :
    pendingPreKey tr stateIdx = some (ek, ct) := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
  rw [hat, Option.map_some]; dsimp only
  simp only [hnodec, Bool.false_eq_true, ↓reduceIte, hrange, List.filterMap_append, List.filterMap_cons]
  rw [List.filterMap_eq_nil_iff.mpr fun i hi => by
    have his := (List.all_eq_true.mp hnone) i hi
    cases hget : tr.getEventAt ComposedEvent i with | none => rfl | some _ => rw [hget] at his; cases his]
  rw [List.nil_append, hhs]; simp only [↓reduceIte, had, List.findSome?_cons]

private theorem noEvent_nil {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (ev : Ev) :
    ¬ (Trace.nil : ExecTrace).EventLogged ev := by
  rintro ⟨_, h⟩
  simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h

private theorem peelEvent_append {Ev E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E} {ev : Ev} (h : (tr.append e).EventLogged ev)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option (ProtocolEvent.ExecEntryT Ev)) = none := by rfl) :
    tr.EventLogged ev := (eventLogged_append_other_iff hnone).mp h

private theorem pendingPreKey_aliceTr {tr0 : ExecTrace} {opkPk : Option DY.Bytes}
    {st : TRState} {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {len0 : Nat}
    (hlen0 : tr0.length = len0) (hnoT : ∀ tev : TREvent, ¬ tr0.EventLogged tev)
    (hnoC : ∀ cev : ComposedEvent, ¬ tr0.EventLogged cev)
    (hst : ((aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).at?
      (len0 + 8) : Option (PersistentGlobalState.State.ExecEntryT
        (PersistentLocalState.LocalState TRState))) = some ⟨{ participant := "alice", state := st }⟩)
    (hhs : (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).EventLoggedAt
      (ComposedEvent.HandshakeSession (st.sessionInfo "alice") (len0 + 5)) (len0 + 7))
    (had : (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).EventLoggedAt
      (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk ek ct keys)
      (len0 + 5)) :
    pendingPreKey (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk)
      (len0 + 8) = some (ek, ct) := by
  have hlen : (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).length = len0 + 9 := by
    simp only [aliceTrOpt, DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen0]
  have hrange : List.range (len0 + 9) = List.range (len0 + 7) ++ (len0 + 7) :: [len0 + 8] := by
    rw [show len0 + 9 = (len0 + 8) + 1 by omega, List.range_succ,
      show len0 + 8 = (len0 + 7) + 1 by omega, List.range_succ, List.append_assoc]; rfl
  have hnoRec : ∀ s' mk pq n rIdx cIdx, ¬ (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).EventLogged
      (TREvent.MessageKey s' .receiver mk pq n rIdx cIdx) := by
    intro s' mk pq n rIdx cIdx hev; unfold aliceTrOpt at hev; dsimp only at hev
    iterate 2 replace hev := peelEvent_append hev
    rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLogged_append_same_iff.mp hev with hev | hbad
    · iterate 6 replace hev := peelEvent_append hev
      exact hnoT _ hev
    · cases hbad
  refine pendingPreKey_of_at (hsIdx := len0 + 7) (pqIdx := len0 + 5) (rest := [len0 + 8]) hst
    (sessionHasDecrypted_eq_false_of_noReceiverKey hnoRec) (by rw [hlen, hrange]) ?_
    (by rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hhs])
    (by rw [DY.Trace.getEventAt_eq_1, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp had])
  rw [List.all_eq_true]; intro i hi; have hi7 : i < len0 + 7 := List.mem_range.mp hi
  cases hget : (aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).getEventAt
      ComposedEvent i with
  | none => rfl
  | some cev =>
    exfalso; simp only [DY.Trace.getEventAt_eq_1] at hget
    rcases hat : ((aliceTrOpt tr0 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) opkPk).at? i :
      Option (ProtocolEvent.ExecEntryT ComposedEvent)) with _ | ⟨⟨cev'⟩⟩
    · simp [hat] at hget
    · unfold aliceTrOpt at hat; dsimp only at hat
      iterate 2 rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, hlen0]; omega)] at hat
      have hev : DY.Trace.EventLogged cev' _ := ⟨i, (DY.Trace.EventLoggedAt_eq_1 cev' i _).mpr hat⟩
      iterate 7 replace hev := peelEvent_append hev
      exact hnoC cev' hev

private theorem noEvent_b1_setup {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (withOpk : Bool) (ev : Ev)
    (h1 : ∀ e : PQXDHEvent, (TraceEntryHas.proj (TraceEntryHas.inj (b1_EvE e) : ExecTrace.Entry) : Option (ProtocolEvent.ExecEntryT Ev)) = none := by intro _; rfl)
    (h2 : ∀ p st, (TraceEntryHas.proj (TraceEntryHas.inj (b1_StE p st) : ExecTrace.Entry) : Option (ProtocolEvent.ExecEntryT Ev)) = none := by intro _ _; rfl)
    (h3 : ∀ m, (TraceEntryHas.proj (TraceEntryHas.inj (b1_NetE m) : ExecTrace.Entry) : Option (ProtocolEvent.ExecEntryT Ev)) = none := by intro _; rfl)
    (h4 : ∀ n, (TraceEntryHas.proj (TraceEntryHas.inj (b1_RndE n) : ExecTrace.Entry) : Option (ProtocolEvent.ExecEntryT Ev)) = none := by intro _; rfl) :
    ¬ (if withOpk then b1_setupTr5 "alice" "bob" else b1_setupTr4 "alice" "bob").EventLogged ev := by
  intro hev; cases withOpk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at hev
     try unfold b1_setupTr5 at hev
     unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 at hev
     repeat (first
       | replace hev := peelEvent_append hev (h1 _) | replace hev := peelEvent_append hev (h2 _ _)
       | replace hev := peelEvent_append hev (h3 _) | replace hev := peelEvent_append hev (h4 _))
     exact noEvent_nil ev hev)

private theorem pendingPreKey_t5 : pendingPreKey t5 30 = some (o1.ek, o1.ct) := by
  have ht4 : t4 = b1_setupTr4 "alice" "bob" := by
    simpa [mkRecords] using setupTrace_false_eq.symm.trans (b1_setupTrace_eq (mkRecords false) (mkRecords_wf false).1)
  exact pendingPreKey_aliceTr (opkPk := none) t4_length
    (fun ev => ht4 ▸ noEvent_b1_setup false ev) (fun ev => ht4 ▸ noEvent_b1_setup false ev)
    t5_stA0_at t5_handshakeSessionA_at t5_aliceDone_at

private theorem pendingPreKey_t5Opk : pendingPreKey t5Opk 34 = some (oOpk.ek, oOpk.ct) := by
  have ht4Opk : t4Opk = b1_setupTr5 "alice" "bob" := by
    simpa [mkRecords] using setupTrace_true_eq.symm.trans (b1_setupTrace_eq (mkRecords true) (mkRecords_wf true).1)
  exact pendingPreKey_aliceTr (opkPk := some (dhPk Symbolic.Proofs.Tests.Shared.Composed.HonestSession.opkB)) t4Opk_length
    (fun ev => ht4Opk ▸ noEvent_b1_setup true ev) (fun ev => ht4Opk ▸ noEvent_b1_setup true ev)
    t5Opk_stA0Opk_at t5Opk_handshakeSessionA_at t5Opk_aliceDone_at

private theorem stepView_eq_visStep {s : Step} {tr tr' : ExecTrace} {wrapped : Bool}
    (hok : s.ok tr = true) (hnext : s.next tr = tr')
    (hs : match s with | .aliceStart .. | .bobStart .. | .messageEncrypt .. => True | _ => False) :
    stepView s tr wrapped = visStep s tr tr' wrapped := by
  unfold stepView visStep; simp only [hok, ↓reduceIte]; rw [hnext]; cases s <;> try cases hs <;> rfl

theorem vis_m0_false (w : Bool) : stepView (m0Of false) t4 w = visStep (m0Of false) t4 t5 false :=
  stepView_eq_visStep m0_ok_false m0_next_false trivial
theorem vis_m0_true (w : Bool) : stepView (m0Of true) t4Opk w = visStep (m0Of true) t4Opk t5Opk false :=
  stepView_eq_visStep m0_ok_true m0_next_true trivial
theorem vis_m1_false : stepView (m1Of false) t5 true = visEncStep t5 t6 o1.ek o1.ct := by
  rw [stepView_eq_visStep m1_ok_false m1_next_false trivial]
  simp only [visStep, m1Of, Bool.false_eq_true, ↓reduceIte, encSendEntry, visEncStep, pendingPreKey_t5]; rfl
theorem vis_m1_true : stepView (m1Of true) t5Opk true = visEncStep t5Opk t6Opk oOpk.ek oOpk.ct := by
  rw [stepView_eq_visStep m1_ok_true m1_next_true trivial]
  simp only [visStep, m1Of, ↓reduceIte, encSendEntry, visEncStep, pendingPreKey_t5Opk]; rfl
theorem vis_m2_false (w : Bool) : stepView (m2Of false) t6 w = visStep (m2Of false) t6 tHandshakeNoOpk true :=
  stepView_eq_visStep m2_ok_false m2_next_false trivial
theorem vis_m2_true (w : Bool) : stepView (m2Of true) t6Opk w = visStep (m2Of true) t6Opk t7Opk true :=
  stepView_eq_visStep m2_ok_true m2_next_true trivial

@[expose] def vis1Comp (withOpk : Bool) : List VisEntry :=
  if withOpk then visStep (m0Of true) t4Opk t5Opk false else visStep (m0Of false) t4 t5 false
@[expose] def vis2Comp (withOpk : Bool) : List VisEntry :=
  if withOpk then visEncStep t5Opk t6Opk oOpk.ek oOpk.ct else visEncStep t5 t6 o1.ek o1.ct
@[expose] def vis3Comp (withOpk : Bool) : List VisEntry :=
  if withOpk then visStep (m2Of true) t6Opk t7Opk true else visStep (m2Of false) t6 tHandshakeNoOpk true
@[expose] def visPrefix2Comp (withOpk : Bool) : List VisEntry := vis1Comp withOpk ++ vis2Comp withOpk
@[expose] def visOfComp (withOpk : Bool) : List VisEntry := visPrefix2Comp withOpk ++ vis3Comp withOpk

theorem modelRunWF_msOf (withOpk : Bool) : ModelRunWF (mkRecords withOpk) (msOf withOpk) := by
  refine ⟨Symbolic.Swarm.CREF.TR.setupRandoms_length (mkRecords withOpk) (mkRecords_wf withOpk).1,
    ?_, ?_, ?_⟩
  · cases withOpk
    · exact setupTrace_false_eq ▸ t4_reach
    · exact setupTrace_true_eq ▸ t4Opk_reach
  · have hstep : ∀ {b : Bool} {tr4 tr5 tr6 : ExecTrace} {st : TRState} {sIdx pqIdx : Nat},
        setupTrace (mkRecords b) = tr4 → (m0Of b).next tr4 = tr5 → (m1Of b).next tr5 = tr6 →
        m1Of b = .messageEncrypt "alice" sIdx 32 pqIdx →
        (tr5.at? sIdx : Option (PersistentGlobalState.State.ExecEntryT
          (PersistentLocalState.LocalState TRState))) = some ⟨{ participant := "alice", state := st }⟩ →
        tr5.length = sIdx + 1 → pqIdx = sIdx + 3 →
        StepsWF (msOf b) (setupTrace (mkRecords b)) := by
      intro b tr4 tr5 tr6 st sIdx pqIdx h4 h0 h1 hm1 hst hlen hpq
      rw [h4]; dsimp only [msOf, StepsWF]
      refine ⟨(stepIn_preCond_iff _ _ _).mpr trivial, trivial, ?_⟩
      rw [h0]
      refine ⟨?_, ?_, ?_⟩
      · unfold Step.PreCond; rw [hm1]; dsimp only [Step.toInput]
        refine (stepIn_preCond_iff _ _ _).mpr ?_
        show DY.Libsignal.TripleRatchet.isCurrentSnapshot tr5 sIdx = true
        simp only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?, hst, hlen, Nat.sub_self]; rfl
      · rw [hm1]; dsimp only [Step.LocalOk, DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx]
        exact ⟨Or.inr (Or.inl rfl), Or.inl (by omega)⟩
      · rw [h1]; cases b <;> exact ⟨(stepIn_preCond_iff _ _ _).mpr trivial, trivial, trivial⟩
    cases withOpk
    · exact hstep setupTrace_false_eq m0_next_false m1_next_false rfl t5_stA0_at t5_length rfl
    · exact hstep setupTrace_true_eq m0_next_true m1_next_true rfl t5Opk_stA0Opk_at t5Opk_length rfl
  · intro i j si sj p k b hij hmi hmj hli _ hlj
    rcases i with _ | _ | _ | i <;>
      simp only [msOf, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq] at hmi
    · subst hmi; cases withOpk <;> cases hli
    · rcases j with _ | _ | _ | j <;> try omega
      · simp only [msOf, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmj
        subst hmj; cases withOpk <;> cases hlj
      · simp only [msOf, List.getElem?_cons_succ, List.getElem?_nil] at hmj; cases hmj
    · subst hmi; cases withOpk <;> cases hli
    · cases hmi

theorem modelRunWF_msPrefix2 (withOpk : Bool) : ModelRunWF (mkRecords withOpk) (msPrefix2 withOpk) :=
  modelRunWF_of_append (b := [m2Of withOpk]) (modelRunWF_msOf withOpk)

theorem exposures_kind_eq_leak {tr tr' : ExecTrace} {w : VisEntry}
    (hw : w ∈ exposures tr tr') : w.kind = .leak := by
  rcases List.mem_append.mp hw with hw | hw <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hw
  · unfold DY.Libsignal.Composed.Refinement.pqExposureAt at hj; split at hj <;> simp at hj <;> subst hj <;> rfl
  · unfold DY.Libsignal.Composed.Refinement.trExposureAt at hj; split at hj <;> simp at hj <;> subst hj <;> rfl

theorem aliceVis_kind_of_mem {tr tr' : ExecTrace} {bh : DY.Libsignal.PQXDH.BundleHandles} {v : VisEntry}
    (hv : v ∈ aliceVis tr tr' bh ++ exposures tr tr') :
    v.kind = .recv ∨ v.kind = .leak ∨ (v.kind = .rng ∧ ∀ t ∈ v.terms, t ∈ (newRandoms tr tr').map (·.1)) := by
  rcases List.mem_append.mp hv with hv | hve
  · rcases List.mem_cons.mp hv with rfl | hv_d
    · exact Or.inl rfl
    · right; right
      rcases hxs : (newRandoms tr tr').map (·.1) with _ | ⟨ek, _ | ⟨ent, rest⟩⟩ <;> rw [hxs] at hv_d ⊢
      · cases hv_d
      · simp only [aliceDraws, List.mem_singleton] at hv_d; subst hv_d
        exact ⟨rfl, fun t ht => by simpa [rngEntry] using ht⟩
      · simp only [aliceDraws, List.mem_cons, List.mem_append,
          DY.Libsignal.Composed.Refinement.kyberCoinEntries, List.mem_map] at hv_d
        rcases hv_d with (rfl | ⟨_, _, rfl⟩) | ⟨d, hd, rfl⟩
        · exact ⟨rfl, fun t ht => List.mem_cons.mpr (Or.inl (by simpa [rngEntry] using ht))⟩
        · exact ⟨rfl, fun t ht => List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl (by simpa using ht)))⟩
        · exact ⟨rfl, fun t ht => by
            simp only [rngEntry, List.mem_singleton] at ht; subst ht
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hd))⟩
  · exact Or.inr (Or.inl (exposures_kind_eq_leak hve))

theorem bobVis_kind_of_mem {tr tr' : ExecTrace} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
    {opk : Option DY.Bytes} {v : VisEntry} (hv : v ∈ bobVis tr tr' mh opk ++ exposures tr tr') :
    v.kind = .recv ∨ v.kind = .accept ∨ v.kind = .leak ∨
      (v.kind = .rng ∧ ∀ t ∈ v.terms, t ∈ (newRandoms tr tr').map (·.1)) := by
  rcases List.mem_append.mp hv with hv | hve
  · simp only [bobVis, List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList, Option.map_eq_some_iff] at hv
    rcases hv with (rfl | ⟨⟨t', _⟩, hr, rfl⟩) | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, fun t ht => by
        simp only [rngEntry, List.mem_singleton] at ht; subst ht; exact List.mem_map_of_mem (f := (·.1)) hr⟩))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (exposures_kind_eq_leak hve)))

theorem newRandoms_mem_bounds {tr tr' : ExecTrace} {ts n : Nat}
    (ht : randTerm ts n ∈ (newRandoms tr tr').map (·.1)) : tr.length ≤ ts ∧ ts < tr'.length := by
  obtain ⟨⟨t', l⟩, hr, heq⟩ := List.mem_map.mp ht
  obtain ⟨i, hi, hmap⟩ := List.mem_filterMap.mp hr
  obtain ⟨e, _, hmeq⟩ := Option.map_eq_some_iff.mp hmap
  injection hmeq with ht' _
  obtain ⟨rfl, _⟩ := mkRand_inj (heq.symm.trans ht'.symm)
  have ⟨hlo, hhi⟩ := List.mem_range'_1.mp hi; exact ⟨hlo, by omega⟩

theorem encDraws_encTr_rng_bounds {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    {pq : DY.Bytes} {v : VisEntry} {ts n : Nat}
    (hv : v ∈ encDraws (newRandoms tr (encTr tr me stH st pq)))
    (hvk : v.kind = .rng) (hmem : randTerm ts n ∈ v.terms) :
    tr.length + 1 ≤ ts ∧ ts < tr.length + 7 := by
  have hat0 : ((encTr tr me stH st pq).at? tr.length : Option DY.Random.ExecEntryT) = some (RndE 32) := by
    unfold encTr; dsimp only; iterate 6 refine at?_le_some (DY.Trace.append_le _ _) ?_
    exact DY.Trace.at?_append tr (RndE 32)
  have hlen_e : (encTr tr me stH st pq).length = tr.length + 7 := by
    simp only [encTr, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hnr : newRandoms tr (encTr tr me stH st pq) = (randTerm tr.length 32, 32) ::
      (List.range' (tr.length + 1) 6).filterMap (fun i =>
        ((encTr tr me stH st pq).at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length)) := by
    unfold newRandoms newIndices; rw [hlen_e, show tr.length + 7 - tr.length = 7 by omega]
    show ((tr.length :: List.range' (tr.length + 1) 6).filterMap _) = _
    simp only [List.filterMap_cons, hat0, Option.map_some]
  rw [hnr] at hv
  simp only [encDraws, List.mem_cons, List.mem_map, List.mem_filter, List.mem_filterMap] at hv
  rcases hv with rfl | ⟨⟨t', _⟩, ⟨⟨i, hi, hmap⟩, _⟩, rfl⟩
  · cases hvk
  · obtain ⟨_, _, heq'⟩ := Option.map_eq_some_iff.mp hmap; injection heq' with ht' _
    obtain ⟨rfl, _⟩ := mkRand_inj ((by simpa [rngEntry] using hmem : randTerm ts n = t').trans ht'.symm)
    have ⟨hlo, hhi⟩ := List.mem_range'_1.mp hi; exact ⟨hlo, by omega⟩

private theorem visEncStep_rng_gt {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    {pq ek ct : DY.Bytes} {v : VisEntry} {ts n : Nat}
    (hv : v ∈ visEncStep tr (encTr tr me stH st pq) ek ct) (hvk : v.kind = .rng) (hmem : randTerm ts n ∈ v.terms) :
    tr.length < ts := by
  rcases List.mem_append.mp hv with hve | hve
  · rcases List.mem_append.mp hve with hv_enc | hv_ls
    · have := (encDraws_encTr_rng_bounds hv_enc hvk hmem).1; omega
    · split at hv_ls <;> simp at hv_ls; subst hv_ls; cases hvk
  · exact absurd (exposures_kind_eq_leak hve) (by rw [hvk]; decide)

theorem ghostWF_msOf (withOpk : Bool) : GhostWF (ghostOf withOpk) (visOfComp withOpk) := by
  have haddr_eq : ((pqxdhSessionParams myParams).sendAddrs .A).getD [] =
      serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ :=
    Symbolic.Swarm.CREF.Cli.Slots.sendAddrs_A_getD_eq_serializeAddresses myParams
  refine ⟨?_, fun _ => Or.inr haddr_eq, ?_⟩
  · intro v hv hvk ts n _ hmem
    have hts_ne : ts ≠ tsM0 withOpk := by
      unfold visOfComp visPrefix2Comp at hv
      rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · cases withOpk <;> (
            rcases aliceVis_kind_of_mem hv1 with h | h | ⟨_, ht⟩ <;> try (rw [hvk] at h; cases h)
            have := (newRandoms_mem_bounds (ht _ hmem)).2
            simp -failIfUnchanged only [t5_length, t5Opk_length, tsM0, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega)
        · cases withOpk <;> (
            have := visEncStep_rng_gt hv2 hvk hmem
            simp -failIfUnchanged only [t5_length, t5Opk_length, tsM0, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega)
      · cases withOpk <;> (
          rcases bobVis_kind_of_mem hv3 with h | h | h | ⟨_, ht⟩ <;> try (rw [hvk] at h; cases h)
          have := (newRandoms_mem_bounds (ht _ hmem)).1
          simp -failIfUnchanged only [t6_length, t6Opk_length, tsM0, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega)
    unfold ghostOf; dsimp only
    by_cases hn32 : (n == 32) = true
    · obtain rfl : n = 32 := beq_iff_eq.mp hn32
      simp only [beq_self_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hts_ne, Bool.false_eq_true]
      split_ifs <;> first | decide | simp [freshBytes]
    · simp only [hn32, Bool.false_eq_true, ↓reduceIte, freshBytes, List.length_replicate]
  · intro v hv hvk
    have hlay : v.layout = .preKeySend := by
      unfold visOfComp visPrefix2Comp at hv
      rcases List.mem_append.mp hv with hv12 | hv3
      · rcases List.mem_append.mp hv12 with hv1 | hv2
        · cases withOpk <;> (rcases aliceVis_kind_of_mem hv1 with h | h | ⟨h, _⟩ <;> (rw [hvk] at h; cases h))
        · cases withOpk <;> (
            rcases List.mem_append.mp hv2 with hw | hw
            · rcases List.mem_append.mp hw with hw | hw
              · rcases hxs : newRandoms _ _ with _ | ⟨_, _⟩ <;> rw [hxs] at hw
                · cases hw
                · simp only [encDraws, List.mem_cons, List.mem_map] at hw
                  rcases hw with rfl | ⟨_, _, rfl⟩ <;> cases hvk
              · split at hw <;> simp at hw; subst hw; rfl
            · have := exposures_kind_eq_leak hw; rw [hvk] at this; cases this)
      · cases withOpk <;> (rcases bobVis_kind_of_mem hv3 with h | h | h | ⟨h, _⟩ <;> (rw [hvk] at h; cases h))
    exact ⟨fun _ _ _ _ _ _ _ => haddr_eq, fun hwh => by rw [hlay] at hwh; cases hwh⟩

theorem ghostWF_msPrefix2 (withOpk : Bool) : GhostWF (ghostOf withOpk) (visPrefix2Comp withOpk) :=
  ghostWF_of_append (ghostWF_msOf withOpk)

end Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
