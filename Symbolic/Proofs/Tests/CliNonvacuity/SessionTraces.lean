/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04 -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces
import all Init.Data.Repr
import Symbolic.Proofs.Swarm.CREF.Cli.DirCodecBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux

/-!
# Concrete Multi-Turn CLI Traces for Session Non-Vacuity

Constructs `CliTraces (runFnToRelation run) myInterp r0 (CliTurn.init (initDirs myInterp r0))`
derivations for `evsHonest` (7 exit-0 calls across Alice and Bob) and `evsExposed` (9 exit-0
calls with two chain-key `.leak` events before Call 7), quantified over all
`(X : UnreachedPqxdhPrimitives)` and `(run : CliRun)` satisfying `CliSpecPqxdh run X myParams`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces

set_option maxRecDepth 200000

open CryptoGames.HMAC (keyToBytes32)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (parsePreKeyWire sentBody EligibleForSessionPromotion recordBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (CliCall CliTurn initDirs peerOf bundleBlob PreKeyNoMatch LeaksFrom
   runEventOf CliTraces InvertsGuarded CoinsFresh runFnToRelation)
open CryptoVerification.E2E (UnreachedPqxdhPrimitives encodeRecordUnderExtras)
open CryptoVerification.SignalSession
  (CliRun CliSpecPqxdh PqParty publicBundleOf encodeDir bundleDir)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (invertsGuarded_of_noInverts)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myParams myInterp pt0 pt1 ptReply0 pt2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (r0 tapeInitBytes cSend0 cSend1 cSendReply0 cSend2 cSend0Vec cSend1Vec cSendReply0Vec cSend2Vec
   rc3Bytes rc4Bytes rc6Bytes rc8Bytes)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04
  (stA1_cli stA2_cli stA3_cli stA4_cli stA5_cli stB0_cli stB1_cli stB2_cli stB3_cli stB4_cli bE_cli x_A
   x_B g_B1 g_A4 pkMsg0 pkMsg1 wire0 wire1 bodyReply0 wireReply0 body2 wire2 rck_A0 sck_A4
   keyToBytes32_rc3 keyToBytes32_rc4 keyToBytes32_rc6 keyToBytes32_rc8 wire0_eq wire1_eq wireReply0_eq
   wire2_eq call1_model call2_model call3_model_X call4_sessionMatches call4_model_X call5_model
   call6_model call7_model call8_model wfPq_stA1 wfPq_stA2 wfPq_stA3 wfPq_stA4 wfPq_stB0 wfPq_stB1
   wfPq_stB2 wfPq_stB3)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCliTraces
  (mkTurn initTurn_eq call0_runInput records_none_of_dir records_some_of_session
   stdinBounded_recv_of_len pqFromHonest_of_mem not_preKeyNoMatch_whisper
   after_alice after_bob step_init step_send step_recv_prekey_bob step_recv_whisper)
open Symbolic.Swarm.CREF (b1_setupRandomsAt_eq)
open Symbolic.Swarm.CREF.Cli
  (pqSession encodeRecordX_eq_recordBytes_of_wfPq sentBody_wireWhisper)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)

/-! ## Concrete `CliCall`s, Leaked Keys, and CLI Event Sequences -/

@[expose] def call0 : CliCall := ⟨"alice", .init (peerOf r0 "alice") bundleDir,
  (publicBundleOf bE_cli).files bundleDir, [], tapeInitBytes⟩
@[expose] def call1 : CliCall := ⟨"alice", .send (peerOf r0 "alice"), [], pt0, cSend0⟩
@[expose] def call2 : CliCall := ⟨"alice", .send (peerOf r0 "alice"), [], pt1, cSend1⟩
@[expose] def call3 : CliCall := ⟨"bob", .recv (peerOf r0 "bob"), [], wire0, rc3Bytes⟩
@[expose] def call4 : CliCall := ⟨"bob", .recv (peerOf r0 "bob"), [], wire1, rc4Bytes⟩
@[expose] def call5 : CliCall := ⟨"bob", .send (peerOf r0 "bob"), [], ptReply0, cSendReply0⟩
@[expose] def call6 : CliCall := ⟨"alice", .recv (peerOf r0 "alice"), [], wireReply0, rc6Bytes⟩
@[expose] def call7 : CliCall := ⟨"alice", .send (peerOf r0 "alice"), [], pt2, cSend2⟩
@[expose] def call8 : CliCall := ⟨"bob", .recv (peerOf r0 "bob"), [], wire2, rc8Bytes⟩

@[expose] def ckrBytes : HwBytes := keyToBytes32 rck_A0
@[expose] def cksBytes : HwBytes := keyToBytes32 sck_A4

@[expose] def runEv0 : RunEvent := runEventOf call0 (some (0, []))
@[expose] def runEv1 : RunEvent := runEventOf call1 (some (0, wire0))
@[expose] def runEv2 : RunEvent := runEventOf call2 (some (0, wire1))
@[expose] def runEv3 : RunEvent := runEventOf call3 (some (0, pt0))
@[expose] def runEv4 : RunEvent := runEventOf call4 (some (0, pt1))
@[expose] def runEv5 : RunEvent := runEventOf call5 (some (0, wireReply0))
@[expose] def runEv6 : RunEvent := runEventOf call6 (some (0, ptReply0))
@[expose] def runEv7 : RunEvent := runEventOf call7 (some (0, wire2))
@[expose] def runEv8 : RunEvent := runEventOf call8 (some (0, pt2))

@[expose] def leakEvCkr : EnvEvent := .leak "alice" ckrBytes
@[expose] def leakEvCks : EnvEvent := .leak "alice" cksBytes
@[expose] def evLeaks : List CliEvent := [.env leakEvCkr, .env leakEvCks]

@[expose] def evsHonest : List CliEvent :=
  [.run runEv0, .run runEv1, .run runEv2, .run runEv3, .run runEv4, .run runEv5, .run runEv6]

@[expose] def evsExposed : List CliEvent :=
  evsHonest ++ [.env leakEvCkr, .env leakEvCks, .run runEv7, .run runEv8]

theorem runEv0_input : runEv0.input = bundleBlob (publicBundleOf bE_cli) :=
  call0_runInput false

/-! ## Session-Specific Wire, Promotion, and Leak Witnesses -/

private theorem sentBody_wire0 : (sentBody wire0).toList = [pkMsg0.inner] := by decide +kernel
private theorem sentBody_wire1 : (sentBody wire1).toList = [pkMsg1.inner] := by decide +kernel

private theorem parsePreKey_msg_eq {w m : HwBytes} {q} (h : parsePreKeyWire w = some q)
    (hm : (parsePreKeyWire w).map (·.message) = some m) : q.message = m := by
  rw [h] at hm; exact Option.some.inj hm

private theorem eligible_call4 :
    EligibleForSessionPromotion (encodeRecordUnderExtras (fun _ => x_B) g_B1) wire1 := by
  rw [encodeRecordX_eq_recordBytes_of_wfPq wfPq_stB1 rfl rfl]
  obtain ⟨p1, hp1⟩ := Option.isSome_iff_exists.mp (by decide +kernel : (parsePreKeyWire wire1).isSome = true)
  have hbk : (parsePreKeyWire wire1).map (fun p => p.baseKey.take 33) =
      some (sessionToRecordRec (pqSession x_B g_B1)).current.aliceBaseKey := by decide +kernel
  rw [hp1] at hbk
  exact ⟨sessionToRecordRec (pqSession x_B g_B1), p1, rfl, rfl, hp1, (Option.some.inj hbk).symm⟩

private theorem not_preKeyNoMatch_call3 {stA : PqParty} {sent : List HwBytes} :
    ¬ PreKeyNoMatch r0 (mkTurn stA stB0_cli sent) call3 := by
  rintro ⟨_, _, _, _, hrec, _⟩
  have h0 : (mkTurn stA stB0_cli sent).records r0 "bob" = none :=
    records_none_of_dir (withOpk := false) (st := stB0_cli) (by simp [mkTurn, show ("bob" : String) ≠ "alice" by decide]) (by decide)
  change (mkTurn stA stB0_cli sent).records r0 "bob" = some _ at hrec; rw [h0] at hrec; cases hrec

private theorem not_preKeyNoMatch_call4 {stA : PqParty} {sent : List HwBytes} :
    ¬ PreKeyNoMatch r0 (mkTurn stA stB1_cli sent) call4 := by
  rintro ⟨_, _, _, _, hrec, hnelig⟩
  have hrecB : (mkTurn stA stB1_cli sent).records r0 "bob" = some (encodeRecordUnderExtras (fun _ => x_B) g_B1) :=
    records_some_of_session (withOpk := false) (st := stB1_cli) (by simp [mkTurn]) rfl
      (by decide) ⟨by decide, by decide, rfl, by decide⟩
  change (mkTurn stA stB1_cli sent).records r0 "bob" = some _ at hrec; rw [hrecB] at hrec
  exact hnelig (Option.some.inj hrec ▸ eligible_call4)

private theorem leaksFrom_evLeaks {stB : PqParty} {sent : List HwBytes} :
    LeaksFrom r0 (mkTurn stA4_cli stB sent) evLeaks := by
  have hrecA : (mkTurn stA4_cli stB sent).records r0 "alice" =
      some (recordBytes (sessionToRecordRec (pqSession x_A g_A4))) := by
    rw [records_some_of_session (withOpk := false) (st := stA4_cli) (by simp [mkTurn]) rfl
          (by decide) ⟨by decide, by decide, rfl, by decide⟩, encodeRecordX_eq_recordBytes_of_wfPq wfPq_stA4 rfl rfl]
  intro e he
  simp only [evLeaks, leakEvCkr, leakEvCks, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨"alice", ckrBytes, Or.inr (Or.inr ⟨sessionToRecordRec (pqSession x_A g_A4), hrecA, Or.inr (Or.inr (Or.inl ?_))⟩), rfl⟩
    exact ⟨((sessionToRecordRec (pqSession x_A g_A4)).current.receiverChains)[0], List.getElem_mem ..,
      Or.inr (Or.inl ⟨(0, ckrBytes), by decide +kernel, rfl⟩)⟩
  · refine ⟨"alice", cksBytes, Or.inr (Or.inr ⟨sessionToRecordRec (pqSession x_A g_A4), hrecA, Or.inr (Or.inl ?_)⟩), rfl⟩
    cases hs : (sessionToRecordRec (pqSession x_A g_A4)).current.senderChain with
    | none => exact absurd hs (by decide +kernel)
    | some sc =>
      have h : ((sessionToRecordRec (pqSession x_A g_A4)).current.senderChain).bind (·.chainKey) = some (0, cksBytes) := by decide +kernel
      rw [hs] at h; exact ⟨sc, rfl, Or.inr ⟨(0, cksBytes), h, rfl⟩⟩

local macro "dir_ok" : tactic =>
  `(tactic| (dsimp only [encodeDir, stA1_cli, stA2_cli, stA3_cli, stA4_cli, stA5_cli,
    stB0_cli, stB1_cli, stB2_cli, stB3_cli, stB4_cli,
    HandshakeModel.stA0_cli, HandshakeModel.stA1_cli, HandshakeModel.stA2_cli,
    HandshakeModel.stB0_cli, HandshakeModel.stB0Marked, List.map, List.flatten]; decide))

local macro "s_send" hSpec:ident "," wf:term "," c:ident "," cv:ident "," body:term "," leaks:term ","
    hp:term "," hdir:term "," hmod:term "," haft:term "," hlk:term : tactic =>
  `(tactic| refine step_send (withOpk := false) $hSpec $wf rfl ⟨by decide, by decide, rfl, by decide⟩
    (c := $c) (coinsVec := $cv) (body := $body) (leaks := $leaks)
    $hp $hdir rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    $hmod (by dir_ok) (by dir_ok) $haft $hlk ?_)

local macro "s_recv_pk" hSpec:ident "," wf:term "," c:ident "," hw:term "," hrc:term ","
    hm:term "," m:term "," hmod:term "," hnm:term : tactic =>
  `(tactic| refine step_recv_prekey_bob (withOpk := false) $hSpec $wf rfl (c := $c) rfl rfl rfl
    $hw $hrc (by decide) (stdinBounded_recv_of_len rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
    $hm (fun _ hq => pqFromHonest_of_mem (by rw [parsePreKey_msg_eq (m := $m) hq (by decide +kernel)]; simp))
    $hmod $hnm (by dir_ok) (by dir_ok) ?_)

local macro "s_recv_wh" hSpec:ident "," wf:term "," c:ident "," hp:term "," hdir:term ","
    hw:term "," hrc:term "," hmod:term "," haft:term : tactic =>
  `(tactic| refine step_recv_whisper (withOpk := false) $hSpec $wf rfl ⟨by decide, by decide, rfl, by decide⟩
    (c := $c) $hp $hdir rfl rfl rfl rfl $hw $hrc (by decide)
    (stdinBounded_recv_of_len rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by simp) $hmod
    (by dir_ok) (by dir_ok) $haft ?_)

private theorem cliTraces_prefix06 (X : UnreachedPqxdhPrimitives) (run : CliRun)
    (hSpec : CliSpecPqxdh run X myParams) {evs : List CliEvent}
    (htail : CliTraces (runFnToRelation run) myInterp r0
      (mkTurn stA4_cli stB3_cli [pkMsg0.inner, pkMsg1.inner, bodyReply0]) evs) :
    CliTraces (runFnToRelation run) myInterp r0 (CliTurn.init (initDirs myInterp r0))
      (evsHonest ++ evs) := by
  have hne : ("bob" : String) ≠ "alice" := by decide
  rw [initTurn_eq false]; unfold evsHonest; simp only [List.cons_append, List.nil_append]
  refine step_init (withOpk := false) hSpec ?_
  s_send hSpec, wfPq_stA1, call1, cSend0Vec, pkMsg0.inner, [], .inl rfl, (by simp [mkTurn, call1]),
    call1_model, (fun _ hscr => after_alice rfl hscr (by simp [call1, sentBody_wire0])), (fun _ h => nomatch h)
  s_send hSpec, wfPq_stA2, call2, cSend1Vec, pkMsg1.inner, [], .inl rfl, (by simp [mkTurn, call2]),
    call2_model, (fun _ hscr => after_alice rfl hscr (by simp [call2, sentBody_wire1])), (fun _ h => nomatch h)
  s_recv_pk hSpec, wfPq_stB0, call3, wire0_eq, keyToBytes32_rc3, (fun _ _ hs => nomatch hs),
    pkMsg0.inner, (call3_model_X X), not_preKeyNoMatch_call3
  s_recv_pk hSpec, wfPq_stB1, call4, wire1_eq, keyToBytes32_rc4, call4_sessionMatches,
    pkMsg1.inner, (call4_model_X X), not_preKeyNoMatch_call4
  s_send hSpec, wfPq_stB2, call5, cSendReply0Vec, bodyReply0, [], .inr rfl, (by simp [mkTurn, call5, hne]),
    call5_model, (fun _ hscr => after_bob rfl (by rintro ⟨_, ⟨_, h⟩, _⟩; cases h) hscr (by simp [call5, wireReply0_eq, sentBody_wireWhisper])), (fun _ h => nomatch h)
  s_recv_wh hSpec, wfPq_stA3, call6, .inl rfl, (by simp [mkTurn, call6]), wireReply0_eq, keyToBytes32_rc6,
    call6_model, (fun _ hscr => after_alice rfl hscr rfl)
  exact htail

theorem cliTraces_honest (X : UnreachedPqxdhPrimitives) (run : CliRun) (hSpec : CliSpecPqxdh run X myParams) :
    CliTraces (runFnToRelation run) myInterp r0 (CliTurn.init (initDirs myInterp r0)) evsHonest := by
  simpa using cliTraces_prefix06 X run hSpec (CliTraces.done _)

theorem cliTraces_exposed (X : UnreachedPqxdhPrimitives) (run : CliRun) (hSpec : CliSpecPqxdh run X myParams) :
    CliTraces (runFnToRelation run) myInterp r0 (CliTurn.init (initDirs myInterp r0)) evsExposed := by
  have hne : ("bob" : String) ≠ "alice" := by decide
  change CliTraces (runFnToRelation run) myInterp r0 (CliTurn.init (initDirs myInterp r0))
    (evsHonest ++ (evLeaks ++ .run runEv7 :: [.run runEv8]))
  refine cliTraces_prefix06 X run hSpec ?_
  s_send hSpec, wfPq_stA4, call7, cSend2Vec, body2, evLeaks, .inl rfl, (by simp [mkTurn, call7]),
    call7_model, (fun _ hscr => after_alice rfl hscr (by simp [call7, wire2_eq, sentBody_wireWhisper])), leaksFrom_evLeaks
  s_recv_wh hSpec, wfPq_stB3, call8, .inr rfl, (by simp [mkTurn, call8, hne]), wire2_eq, keyToBytes32_rc8,
    call8_model, (fun _ hscr => after_bob rfl (not_preKeyNoMatch_whisper wire2_eq) hscr rfl)
  exact CliTraces.done _

theorem evsHonest_all_exit0 : ∀ ev : RunEvent, .run ev ∈ evsHonest → ∃ out, ev.exit = some (0, out) := by
  intro ev h; simp only [evsHonest, List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem evsExposed_all_exit0 : ∀ ev : RunEvent, .run ev ∈ evsExposed → ∃ out, ev.exit = some (0, out) := by
  intro ev h; simp only [evsExposed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
    CliEvent.run.injEq, reduceCtorEq] at h
  rcases h with h | rfl | rfl
  · exact evsHonest_all_exit0 ev h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem invertsGuarded_honest : InvertsGuarded myInterp r0 evsHonest := invertsGuarded_of_noInverts rfl
theorem invertsGuarded_exposed : InvertsGuarded myInterp r0 evsExposed := invertsGuarded_of_noInverts rfl

local macro "prove_coinsFresh" : tactic =>
  `(tactic| (
    unfold CoinsFresh DY.Libsignal.Composed.Refinement.Cli.setupDHSecrets
      DY.Libsignal.Composed.Refinement.secretBytes
    rw [b1_setupRandomsAt_eq _ (by decide +kernel)]; decide +kernel))

theorem coinsFresh_honest : CoinsFresh r0 evsHonest := by prove_coinsFresh
theorem coinsFresh_exposed : CoinsFresh r0 evsExposed := by prove_coinsFresh

end Symbolic.Proofs.Tests.CliNonvacuity.SessionTraces
