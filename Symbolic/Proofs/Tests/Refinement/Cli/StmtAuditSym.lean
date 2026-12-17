/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Refinement.Cli.Cheval26.Session -- proof-setup: allow-public-import
import Init.Data.Repr
import Init.Data.String.Defs
import DY.Actions.Network
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Tests.Refinement.Cli.StdinGuard
import DyLeanLemmas.DY.Actions.Network
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredAsmLevelSecurity -- proof-setup: allow-public-import

/-!
# Non-Vacuity, Boundary, and Falsifiability Checks for `Composed/Cli/`

Verifies canonical-path and turn-state properties, inhabited `ValidCall` and `CliTracesMoves`
clauses with negative guard boundaries, `CoinSplit`, `CallsMatchSchedules`, `FilesVisible`, and
`HooksMatchInterpretation` checks, and falsifiability of `CompRefinesCliMoves` and
`CompAsmSecurityCliMoves`.
-/

public section

set_option autoImplicit false
namespace Symbolic.Proofs.Tests.Refinement.Cli.StmtAuditSym

open DY DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Tests.Refinement.Cli
open Symbolic.Swarm.COMPOSED
open Arm64 (normalizePath)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.SignalSession (Inputs Outcome partyDirs filesOf bundleDir coinsFile sessionFile)
open Symbolic.Proofs.Tests.Refinement.Cli.Cheval26
  (chevalSessionBytes chevalSessionBytes_ne_nil chevalSessionBytes_lt)

/-! ## Path Canonicalization and Turn-State Properties -/

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem sessionPathOf_str_cases (r : ProtocolSetup) (p : Participant) :
    sessionPathOf r p = "sessions/" ++ (bobUuid ++ "." ++ "1") ∨
    sessionPathOf r p = "sessions/" ++ (aliceUuid ++ "." ++ "1") := by
  by_cases hp : p = r.alice <;>
    simp [sessionPathOf, peerOf, peerNameOf, sessionFile,
      CryptoVerification.SignalSession.Address.text, nat_repr_one, hp]

theorem samePath_dot_aliases (r : ProtocolSetup) (p : Participant) :
    SamePath "./coins" "coins" = true ∧ SamePath "./bundle/id_pub" "bundle/id_pub" = true ∧
    SamePath ("./" ++ sessionPathOf r p) (sessionPathOf r p) = true := by
  rcases sessionPathOf_str_cases r p with hs | hs <;> (rw [hs]; exact ⟨rfl, rfl, by decide⟩)

theorem scrub_deletes_coins_and_bundle (d : DirectorySnapshot) :
    scrub d "coins" = none ∧ scrub d "./coins" = none ∧
    scrub d "bundle/id_pub" = none ∧ scrub d "./bundle/id_pub" = none := ⟨rfl, rfl, rfl, rfl⟩

theorem scrub_preserves_party_files (d : DirectorySnapshot) (r : ProtocolSetup)
    (p : Participant) :
    scrub d "address" = d "address" ∧ scrub d "identity_key" = d "identity_key" ∧
    scrub d "identity-key-pair" = d "identity-key-pair" ∧
    scrub d (sessionPathOf r p) = d (sessionPathOf r p) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rcases sessionPathOf_str_cases r p with hs | hs <;> (rw [hs]; unfold scrub; rw [show
    (SamePath _ coinsFile || (normalizePath _).head? == some bundleDir) = false by decide]; rfl)

theorem clearSession_deletes_session_and_alias (t : CliTurn) (r : ProtocolSetup)
    (p : Participant) :
    (t.clearSession r p).dirs p (sessionPathOf r p) = none ∧
    (t.clearSession r p).dirs p ("./" ++ sessionPathOf r p) = none := by
  have hself : SamePath (sessionPathOf r p) (sessionPathOf r p) = true := by simp [SamePath]
  simp [CliTurn.clearSession, hself, (samePath_dot_aliases r p).2.2]

theorem clearSession_preserves_non_session (t : CliTurn) (r : ProtocolSetup) (p : Participant) :
    (t.clearSession r p).dirs p "address" = t.dirs p "address" ∧
    (t.clearSession r p).dirs p "identity_key" = t.dirs p "identity_key" ∧
    (t.clearSession r p).dirs p "identity-key-pair" = t.dirs p "identity-key-pair" := by
  rcases sessionPathOf_str_cases r p with hs | hs <;>
    (have h1 : SamePath "address" (sessionPathOf r p) = false := by rw [hs]; decide
     have h2 : SamePath "identity_key" (sessionPathOf r p) = false := by rw [hs]; decide
     have h3 : SamePath "identity-key-pair" (sessionPathOf r p) = false := by rw [hs]; decide
     simp [CliTurn.clearSession, h1, h2, h3])

theorem clearSession_bobOff_behavior (t : CliTurn) (r : ProtocolSetup) (hne : r.alice ≠ r.bob) :
    (t.clearSession r r.bob).bobOff = false ∧ (t.clearSession r r.alice).bobOff = t.bobOff := by
  simp [CliTurn.clearSession, hne]

theorem leakRecords_bobOff (t : CliTurn) (r : ProtocolSetup) (hoff : t.bobOff = true)
    (hne : r.alice ≠ r.bob) :
    t.leakRecords r r.bob = none ∧ t.leakRecords r r.alice = t.records r r.alice := by
  simp [CliTurn.leakRecords, hoff, hne]

theorem not_cliNextCall_of_bobOff {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} (hoff : t.bobOff = true) (hp : c.party = r.bob) :
    ¬ ValidCall interp r t c := fun h => h.2.2.2.1 hoff hp

theorem not_filesVisible_dot_or_stdio :
    ¬ FilesVisible [(".", [])] ∧ ¬ FilesVisible [("<stdin>", [])] :=
  ⟨fun h => (h _ (.head _)).1 rfl, fun h => (h _ (.head _)).2.1 (by decide)⟩

/-! ## Inhabited Clauses and Negative Guard Boundaries -/

def auditSessionBytes : HwBytes := chevalSessionBytes
theorem auditSessionBytes_wf : auditSessionBytes ≠ [] ∧ auditSessionBytes.length < 2 ^ 31 :=
  ⟨chevalSessionBytes_ne_nil, chevalSessionBytes_lt⟩

def aliceSessPath : String := sessionPathOf testRecords testRecords.alice
def aliceSessFiles : List (String × HwBytes) :=
  commonFiles cliWitnessInterp testRecords testRecords.alice ++ [(aliceSessPath, auditSessionBytes)]
def bobInitFiles : List (String × HwBytes) :=
  commonFiles cliWitnessInterp testRecords testRecords.bob ++
    bobPreKeyFiles cliWitnessInterp testRecords

private theorem aliceSessPath_eq : aliceSessPath = "sessions/" ++ (bobUuid ++ "." ++ "1") := by
  simp [aliceSessPath, sessionPathOf, peerOf, peerNameOf, sessionFile,
    CryptoVerification.SignalSession.Address.text, nat_repr_one]

private theorem aliceSessPath_fp : CliFilePath aliceSessPath := by
  rw [aliceSessPath_eq]; decide

private theorem aliceSessFiles_fp : ∀ x ∈ aliceSessFiles, CliFilePath x.1 := fun x hx =>
  (List.mem_append.mp hx).elim (commonFiles_alice_cliFilePath cliWitnessInterp testRecords x)
    fun h => by rw [List.mem_singleton.mp h]; exact aliceSessPath_fp

private theorem bobInitFiles_fp : ∀ x ∈ bobInitFiles, CliFilePath x.1 := fun x hx =>
  (List.mem_append.mp hx).elim (commonFiles_bob_cliFilePath testRecords_wf.1 x)
    (bobPreKeyFiles_cliFilePath rfl rfl rfl x)

set_option maxRecDepth 32768 in
private theorem aliceSessFiles_bounded : ∀ x ∈ aliceSessFiles, x.2.length < 2 ^ 31 := fun x hx =>
  (List.mem_append.mp hx).elim
    (commonFiles_alice_bounded cliWitnessInterp_cryptoEquationsHold testRecords_wf x)
    fun h => by rw [List.mem_singleton.mp h]; exact auditSessionBytes_wf.2

private theorem bobInitFiles_bounded : ∀ x ∈ bobInitFiles, x.2.length < 2 ^ 31 := fun x hx =>
  (List.mem_append.mp hx).elim
    (commonFiles_bob_bounded cliWitnessInterp_cryptoEquationsHold testRecords_wf x)
    (bobPreKeyFiles_bounded cliWitnessInterp_cryptoEquationsHold testRecords_wf rfl x)

def aliceSessionTurn : CliTurn :=
  ⟨fun q => if q = testRecords.alice then filesOf aliceSessFiles
            else initDirs cliWitnessInterp testRecords q, [], false⟩

private theorem aliceSessionTurn_records_alice :
    aliceSessionTurn.records testRecords testRecords.alice = some auditSessionBytes := by
  have hn : normalizePath aliceSessPath ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := by
    rw [aliceSessPath_eq]; decide
  have hf : filesOf aliceSessFiles (sessionPathOf testRecords testRecords.alice) =
      some auditSessionBytes :=
    filesOf_last_session (recBytes := auditSessionBytes)
      (commonFiles_alice_cliFilePath cliWitnessInterp testRecords) aliceSessPath_fp hn
  unfold CliTurn.records aliceSessionTurn; simp only [↓reduceIte, hf, auditSessionBytes_wf.1]

def testSendCall : CliCall :=
  ⟨testRecords.alice, .send (peerOf testRecords testRecords.alice), [], [], List.replicate 64 0#8⟩

theorem cliNextCall_send_satisfiable :
    ∃ c : CliCall, (∃ peer, c.cmd = .send peer) ∧
      ValidCall cliWitnessInterp testRecords aliceSessionTurn c := by
  refine ⟨testSendCall, ⟨_, rfl⟩, ?_⟩
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, testSendCall]
  exact ⟨List.length_replicate, by decide,
    by simpa [aliceSessionTurn] using
      filesBounded_of_cliFilePaths aliceSessFiles_fp aliceSessFiles_bounded,
    (fun h => nomatch h), .inl rfl, rfl, rfl, by dsimp only [aliceSessionTurn]; decide,
    by rw [aliceSessionTurn_records_alice]; simp⟩

def testRecvWhisperCall : CliCall :=
  ⟨testRecords.alice, .recv (peerOf testRecords testRecords.alice), [], [wireWhisperTag],
   List.replicate 32 0#8⟩

theorem cliNextCall_recv_whisper_satisfiable :
    ∃ (c : CliCall) (body : HwBytes), (∃ peer, c.cmd = .recv peer) ∧
      c.stdin = wireWhisperTag :: body ∧
      ValidCall cliWitnessInterp testRecords aliceSessionTurn c := by
  have htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec [] =
      .error (.ciphertextMessageTooShort 0) := rfl
  refine ⟨testRecvWhisperCall, [], ⟨_, rfl⟩, rfl, ?_⟩
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, testRecvWhisperCall]
  refine ⟨List.length_replicate,
    ⟨fun _ h => by injection h with _ hb; subst hb; decide, fun hnw => absurd rfl hnw,
     fun _ hq => by simp [parsePreKeyWire, wireWhisperTag, wirePrekeyTag] at hq,
     fun _ _ _ _ _ _ _ _ _ _ _ h => by
       have hh := congrArg List.head? h; simp [preKeyWire, wireWhisperTag, wirePrekeyTag] at hh⟩,
    by simpa [aliceSessionTurn] using
      filesBounded_of_cliFilePaths aliceSessFiles_fp aliceSessFiles_bounded,
    (fun h => nomatch h), .inl rfl, rfl, rfl,
    .inl ⟨by rw [aliceSessionTurn_records_alice]; simp, [], rfl,
      fun _ hm => by rw [htry] at hm; cases hm⟩⟩

def auditPreKeyBytes : HwBytes :=
  preKeyWire none 0 0 0 (ecKey (List.replicate 32 0#8)) (List.replicate 32 0#8)
    (List.replicate 1568 0#8) []

theorem canonicalPreKey_auditPreKeyBytes : CanonicalPreKey auditPreKeyBytes :=
  ⟨none, 0, 0, 0, List.replicate 32 0#8, List.replicate 32 0#8, List.replicate 1568 0#8, [],
    List.length_replicate, List.length_replicate, List.length_replicate, rfl⟩

theorem parsePreKeyWire_auditPreKeyBytes : parsePreKeyWire auditPreKeyBytes = none :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)

def testRecvPreKeyCall : CliCall :=
  ⟨testRecords.bob, .recv (peerOf testRecords testRecords.bob), [], auditPreKeyBytes,
   List.replicate 32 0#8⟩

theorem cliNextCall_testRecvPreKeyCall :
    ValidCall cliWitnessInterp testRecords
      (CliTurn.init (initDirs cliWitnessInterp testRecords)) testRecvPreKeyCall := by
  have hdirs : (CliTurn.init (initDirs cliWitnessInterp testRecords)).dirs testRecords.bob =
      filesOf bobInitFiles := by
    simp [CliTurn.init, initDirs, testRecords_wf.1.symm, bobInitFiles]
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, testRecvPreKeyCall]
  refine ⟨List.length_replicate,
    ⟨(fun _ h => by
       have hh := congrArg List.head? h; change some wirePrekeyTag = some wireWhisperTag at hh
       cases hh),
     (fun _ => by decide +kernel),
     (fun _ hq => by rw [parsePreKeyWire_auditPreKeyBytes] at hq; cases hq),
     (fun pkId sId kId rId ik ek ct msg _ _ _ h => by
       have hlen := StdinGuard.msg_length_le_preKeyWire pkId sId kId rId (ecKey ik) ek ct msg
       rw [← h] at hlen
       have : auditPreKeyBytes.length < 2048 := by decide +kernel
       omega)⟩,
    by simpa [hdirs] using filesBounded_of_cliFilePaths bobInitFiles_fp bobInitFiles_bounded,
    (fun h => nomatch h), .inr rfl, rfl, rfl,
    .inr ⟨rfl, .inl (canonicalPreKey_head_ne_whisper canonicalPreKey_auditPreKeyBytes),
      fun _ hq => by rw [parsePreKeyWire_auditPreKeyBytes] at hq; cases hq⟩⟩

theorem cliNextCall_recv_prekey_satisfiable :
    ∃ c : CliCall, (∃ peer, c.cmd = .recv peer) ∧ CanonicalPreKey c.stdin ∧
      ValidCall cliWitnessInterp testRecords
        (CliTurn.init (initDirs cliWitnessInterp testRecords)) c :=
  ⟨testRecvPreKeyCall, ⟨_, rfl⟩, canonicalPreKey_auditPreKeyBytes, cliNextCall_testRecvPreKeyCall⟩

private theorem cliNextCall_init_of_alice_dirs {t : CliTurn} (hbob : t.bobOff = false)
    (hd : t.dirs testRecords.alice =
      filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice)) :
    ValidCall cliWitnessInterp testRecords t testInitCall := by
  have hrec : t.records testRecords testRecords.alice = none := by
    simpa [CliTurn.records, CliTurn.init, initDirs, hd] using
      initDirs_alice_no_session cliWitnessInterp testRecords
  dsimp only [ValidCall, StdinBounded, BobCallAllowed, testInitCall]
  refine ⟨List.length_replicate, trivial, ?_, by simp [hbob], rfl, rfl, rfl, rfl, hrec,
    honestBundleDir_to_flat_and_honest
      (honestBundleDir_honestPublicBundle cliWitnessInterp_cryptoEquationsHold testRecords_wf)⟩
  rw [hd]
  exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath cliWitnessInterp testRecords)
    (commonFiles_alice_bounded cliWitnessInterp_cryptoEquationsHold testRecords_wf)

private theorem testInit_inputsFor_of_dirs {t : CliTurn}
    (hd : t.dirs testRecords.alice =
      filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice)) :
    InputsFor testInitCall (t.dirs testInitCall.party) testInitInputs := by
  change InputsFor testInitCall (t.dirs testRecords.alice) testInitInputs
  rw [hd]; exact testInitCall_inputsFor

theorem cliTraces_clear_satisfiable :
    ¬ ValidCall cliWitnessInterp testRecords aliceSessionTurn testInitCall ∧
    ∃ τ calls, calls ≠ [] ∧
      CliTracesMoves (fun _ _ => True) cliWitnessInterp testRecords aliceSessionTurn τ calls := by
  refine ⟨fun hc => by
    have hm := hc.2.2.2.2; simp [testInitCall, aliceSessionTurn_records_alice] at hm, ?_⟩
  let t1 := aliceSessionTurn.clearSession testRecords testRecords.alice
  have hd1 : t1.dirs testRecords.alice =
      filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice) :=
    clearSession_filesOf_eq (commonFiles_alice_cliFilePath cliWitnessInterp testRecords)
      aliceSessPath_fp (fun x hx => by
        have hpeer : peerNameOf testRecords testRecords.alice = bobUuid := rfl
        rw [show sessionPathOf testRecords testRecords.alice = aliceSessPath from rfl,
          aliceSessPath_eq]
        simp only [commonFiles, hpeer, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
      (by simp [SamePath, aliceSessPath]) (initDirs cliWitnessInterp testRecords) [] false
  exact ⟨_, _, by simp, CliTracesMoves.clear testRecords.alice
    (CliTracesMoves.step (leaks := []) (code := 0) (out := [])
      (files := t1.dirs testInitCall.party) (fun _ h => nomatch h)
      (cliNextCall_init_of_alice_dirs (by simp [CliTurn.clearSession, aliceSessionTurn]) hd1)
      (testInit_inputsFor_of_dirs hd1) trivial (CliTracesMoves.done _))⟩

private theorem init_alice_dirs :
    (CliTurn.init (initDirs cliWitnessInterp testRecords)).dirs testRecords.alice =
      filesOf (commonFiles cliWitnessInterp testRecords testRecords.alice) := by
  simp [CliTurn.init, initDirs]

theorem cliTraces_stop_aborted_and_none_satisfiable :
    (∃ τ calls, CliTracesMoves (fun _ o => o = some .aborted) cliWitnessInterp testRecords
      (CliTurn.init (initDirs cliWitnessInterp testRecords)) τ calls) ∧
    (∃ τ calls, CliTracesMoves (fun _ o => o = none) cliWitnessInterp testRecords
      (CliTurn.init (initDirs cliWitnessInterp testRecords)) τ calls) := by
  have hnc := cliNextCall_init_of_alice_dirs rfl init_alice_dirs
  have hinp0 := testInit_inputsFor_of_dirs init_alice_dirs
  exact ⟨⟨_, _, CliTracesMoves.stop (leaks := []) (fun _ h => nomatch h) hnc hinp0 rfl (.inl rfl)⟩,
    ⟨_, _, CliTracesMoves.stop (leaks := []) (fun _ h => nomatch h) hnc hinp0 rfl (.inr rfl)⟩⟩

/-- Live `CliTraces.stop` (`Statement.lean`) admits `some .aborted` and rejects `none` runs. -/
theorem live_cliTraces_stop_aborted_only : (∃ evs, evs ≠ [] ∧
      DY.Libsignal.Composed.Refinement.Cli.CliTraces (fun _ o => o = some .aborted)
        cliWitnessInterp testRecords (CliTurn.init (initDirs cliWitnessInterp testRecords)) evs) ∧
    (∀ t evs, DY.Libsignal.Composed.Refinement.Cli.CliTraces (fun _ o => o = none)
        cliWitnessInterp testRecords t evs →
      ∀ ev, DY.Libsignal.HwEvents.CliEvent.run ev ∉ evs) := by
  refine ⟨⟨_, by simp, DY.Libsignal.Composed.Refinement.Cli.CliTraces.stop (leaks := [])
      (fun _ h => nomatch h) (cliNextCall_init_of_alice_dirs rfl init_alice_dirs)
      (testInit_inputsFor_of_dirs init_alice_dirs) rfl rfl⟩, fun t evs htr => ?_⟩
  induction htr with
  | done _ => intro _ h; cases h
  | clear _ _ ih => exact ih
  | breakInvert _ _ ih =>
    intro ev hmem; exact (List.mem_cons.mp hmem).elim (fun h => nomatch h) (ih ev)
  | step _ _ _ hRel _ _ => cases hRel
  | stop _ _ _ hRel habort => cases hRel.symm.trans habort

/-- `FilesVisible` rejects leading-`/` and `..` paths (`ElfImage.loadState` rejection). -/
theorem not_filesVisible_slash_or_dotdot :
    ¬ FilesVisible [("/coins", [0#8])] ∧ ¬ FilesVisible [("../coins", [0#8])] :=
  ⟨fun h => absurd (h _ (.head _)).2.2.1 (by decide),
   fun h => absurd (h _ (.head _)).2.2.2.1 (by decide)⟩

/-- Exercises `CliReachable` beyond `.init` across `.step` and `.clear`, reaching distinct turns
where `testSendCall` becomes valid (`t1 ≠ t0`) and session deletion restores `init` (`t2 ≠ t1`). -/
theorem cliReachable_step_and_clear_satisfiable :
    let t0 := CliTurn.init (initDirs cliWitnessInterp testRecords)
    let Rel : Inputs → Option Outcome → Prop :=
      fun _ o => o = some (.exited 0 [] (filesOf aliceSessFiles))
    ∃ t1 t2 : CliTurn, t1 ≠ t0 ∧ t2 ≠ t1 ∧ CliReachable Rel cliWitnessInterp testRecords t0 t1 ∧
      ValidCall cliWitnessInterp testRecords t1 testSendCall ∧
      CliReachable Rel cliWitnessInterp testRecords t0 t2 ∧
      t2.records testRecords testRecords.alice = none := by
  intro t0 Rel
  let t1 := t0.after testRecords testInitCall 0 [] (filesOf aliceSessFiles)
  have hr1 : CliReachable Rel cliWitnessInterp testRecords t0 t1 :=
    CliReachable.step CliReachable.init (cliNextCall_init_of_alice_dirs rfl init_alice_dirs)
      (testInit_inputsFor_of_dirs init_alice_dirs) rfl
  have hrec1 : t1.records testRecords testRecords.alice = some auditSessionBytes := by
    have hsp := (scrub_preserves_party_files (filesOf aliceSessFiles)
      testRecords testRecords.alice).2.2.2
    have hrec_a := aliceSessionTurn_records_alice
    unfold CliTurn.records aliceSessionTurn at hrec_a; simp only [↓reduceIte] at hrec_a
    unfold CliTurn.records t1 CliTurn.after
    have hp : testInitCall.party = testRecords.alice := rfl
    simp only [hp, ↓reduceIte, hsp]; exact hrec_a
  have hne10 : t1 ≠ t0 := fun heq => by
    rw [heq, initDirs_alice_no_session cliWitnessInterp testRecords] at hrec1; cases hrec1
  have hfb1 : FilesBounded (t1.dirs testRecords.alice) := fun p content hsc => by
    have hp : testInitCall.party = testRecords.alice := rfl
    simp only [t1, CliTurn.after, hp, ↓reduceIte, scrub] at hsc
    split at hsc; · cases hsc
    exact filesBounded_of_cliFilePaths aliceSessFiles_fp aliceSessFiles_bounded p content hsc
  have hbob1 : t1.bobOff = false := by
    have hne : testInitCall.party ≠ testRecords.bob := testRecords_wf.1
    simp [t1, CliTurn.after, t0, CliTurn.init, PreKeyNoMatch, hne]
  have hsend1 : ValidCall cliWitnessInterp testRecords t1 testSendCall := by
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, testSendCall]
    exact ⟨List.length_replicate, by decide, hfb1, by simp [hbob1], .inl rfl, rfl, rfl,
      by simp [t1, CliTurn.after, t0, CliTurn.init, testInitCall], by rw [hrec1]; simp⟩
  let t2 := t1.clearSession testRecords testRecords.alice
  have hrec2 : t2.records testRecords testRecords.alice = none := by
    simp [CliTurn.records, t2, (clearSession_deletes_session_and_alias t1 testRecords _).1]
  exact ⟨t1, t2, hne10, (fun heq => by rw [heq, hrec1] at hrec2; cases hrec2), hr1, hsend1,
    CliReachable.clear testRecords.alice hr1, hrec2⟩

theorem not_cliNextCall_wrong_coinsLen {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} (h : c.coins.length ≠ coinsLen c.cmd) :
    ¬ ValidCall interp r t c := fun hc => h hc.1

theorem not_canonicalPreKey_nil : ¬ CanonicalPreKey [] := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩; simp [preKeyWire] at h

theorem not_cliNextCall_init_when_session_exists {interp : ExternInterpretation}
    {r : ProtocolSetup} {t : CliTurn} {c : CliCall}
    {peer : CryptoVerification.SignalSession.Address} {dir : String}
    (hcmd : c.cmd = .init peer dir) (hsess : t.records r r.alice ≠ none) :
    ¬ ValidCall interp r t c := fun hc => by
  have hm := hc.2.2.2.2; rw [hcmd] at hm; exact hsess hm.2.2.2.2.1

theorem not_cliNextCall_send_when_no_session {interp : ExternInterpretation} {r : ProtocolSetup}
    {t : CliTurn} {c : CliCall} {peer : CryptoVerification.SignalSession.Address}
    (hcmd : c.cmd = .send peer) (hsess : t.records r c.party = none) :
    ¬ ValidCall interp r t c := fun hc => by
  have hm := hc.2.2.2.2; rw [hcmd] at hm; exact hm.2.2.2.2 hsess

/-! ## `CoinSplit` and `CallsMatchSchedules` Checks -/

theorem coinSplit_multi_piece_and_tail_drop :
    CoinSplit [.rng [1#8, 2#8, 3#8, 4#8]] [.rng [1#8, 2#8], .rng [3#8]] := by
  simpa using CoinSplit.split (pieces := [[1#8, 2#8], [3#8]])
    (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> decide) ⟨[4#8], rfl⟩ CoinSplit.nil

theorem coinSplit_preserves_non_rng :
    CoinSplit [.pt [9#8], .rng [1#8, 2#8], .send [7#8]] [.pt [9#8], .rng [1#8], .send [7#8]] :=
  CoinSplit.keep (fun _ h => nomatch h) (CoinSplit.split (pieces := [[1#8]])
    (fun p hp => by simp at hp; subst hp; decide) ⟨[2#8], rfl⟩
    (CoinSplit.keep (fun _ h => nomatch h) CoinSplit.nil))

private theorem coinSplit_singleton_rng {b : HwBytes} {l2 : List MachineEvent}
    (h : CoinSplit [.rng b] l2) :
    ∃ pieces : List HwBytes, (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: b ∧ l2 = pieces.map .rng := by
  generalize hl : ([MachineEvent.rng b] : List MachineEvent) = l1 at h
  cases h with
  | nil => cases hl
  | keep hne _ => simp at hl; exact absurd hl.1.symm (hne b)
  | @split _ pieces _ _ hne hpref hrest =>
    simp at hl; obtain ⟨rfl, rfl⟩ := hl; cases hrest; exact ⟨pieces, hne, hpref, by simp⟩

theorem not_coinSplit_mismatched_send : ¬ CoinSplit [.send [1#8]] [.send [2#8]] := by
  intro h; cases h

theorem not_coinSplit_non_prefix_rng : ¬ CoinSplit [.rng [0#8]] [.rng [1#8]] := by
  intro h; obtain ⟨pieces, _, hpref, hr⟩ := coinSplit_singleton_rng h
  rcases pieces with _ | ⟨p1, _ | ⟨_, _⟩⟩ <;> simp at hr
  subst p1; rcases hpref with ⟨_, htl⟩; simp at htl

theorem not_coinSplit_empty_piece : ¬ CoinSplit [.rng [1#8]] [.rng [], .rng [1#8]] := by
  intro h; obtain ⟨pieces, hne, _, hr⟩ := coinSplit_singleton_rng h
  rcases pieces with _ | ⟨p1, _⟩ <;> simp at hr
  exact hne p1 (.head _) hr.1

theorem callsFit_last_ok_free (p q : Participant) :
    CallsMatchSchedules [(p, true), (q, false)] [p, q, p] (fun _ => true) :=
  ⟨⟨[p], rfl⟩, fun k _ _ hk hget => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp at hget; exact hget.2.symm⟩

theorem not_callsFit_wrong_party {p q : Participant} (hne : p ≠ q) :
    ¬ CallsMatchSchedules [(p, true)] [q] (fun _ => true) := by
  rintro ⟨⟨_, h⟩, _⟩; simp at h; exact hne h.1

theorem not_callsFit_wrong_intermediate_ok (p q : Participant) :
    ¬ CallsMatchSchedules [(p, true), (q, true)] [p, q] (fun _ => false) :=
  fun h => nomatch h.2 0 p true (by simp) rfl

/-! ## `HooksMatchInterpretation` Checks -/

theorem hooksAgree_cliWitness :
    ExternContractsHoldCli cliWitnessInterp ∧
      HooksMatchInterpretation cliWitnessInterp cliWitnessHooks :=
  ⟨cliWitnessInterp_contracts, cliWitnessHooks_agree⟩

theorem not_hooksAgree_flipped_pubKey : ¬ HooksMatchInterpretation cliWitnessInterp
      { cliWitnessHooks with
        C := { cliWitnessHooks.C with pubKey := fun _ => List.Vector.replicate 32 0#8 } } := fun h => by
  have h2 := (h.2.2.2.2.1 (List.Vector.replicate 32 0#8)).symm.trans
    (cliWitnessHooks_agree.2.2.2.2.1 (List.Vector.replicate 32 0#8))
  exact absurd (Option.some.inj h2) (by dsimp only [cliWitnessHooks]; decide)

theorem not_hooksAgree_flipped_decaps : ¬ HooksMatchInterpretation cliWitnessInterp
      { cliWitnessHooks with
        Q := { cliWitnessHooks.Q with decaps := fun _ _ => List.Vector.replicate 32 1#8 } } := fun h => by
  have h2 := (h.2.2.2.2.2.2 (List.Vector.replicate 3168 0#8) (List.Vector.replicate 1568 0#8)).symm.trans
    (cliWitnessHooks_agree.2.2.2.2.2.2 (List.Vector.replicate 3168 0#8) (List.Vector.replicate 1568 0#8))
  exact absurd (Option.some.inj h2) (by dsimp only [cliWitnessHooks]; decide)

/-! ## Falsifiability and Trace-Level Non-Tautology -/

theorem not_compRefinesCliBinary_nil : ¬ CompRefinesCliBinaryLegacy [] := by
  rintro ⟨_, _, h, _⟩; cases h

theorem compRefinesCli_of_compAsmSecurityCli {ω : Type} {Agree : ExternInterpretation → ω → Prop}
    {R : ExternInterpretation → ω → Inputs → Option Outcome → Prop}
    (h : CompAsmSecurityCliMoves Agree R) : CompRefinesCliMoves Agree R :=
  fun interp hc W hw r hr => let ⟨S, hS⟩ := h interp hc W hw r hr
    ⟨S, fun τ calls htr who ok hfit =>
      (hS τ calls htr who ok hfit).elim (.inl ∘ And.left) .inr⟩

def rogueRel : ExternInterpretation → Unit → Inputs → Option Outcome → Prop :=
  fun _ _ _ o => o = some (.exited 0 [] (fun _ => none))

private theorem exposures_kind_leak {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') : v.kind = .leak := by
  rcases List.mem_append.mp hv with h1 | h2 <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp ‹_›
  · unfold pqExposureAt at hj; split at hj <;> cases hj <;> rfl
  · unfold trExposureAt at hj; split at hj <;> cases hj <;> rfl

private theorem runMoves_mem_vis_anchored : ∀ {ms : List Move} {tr : ExecTrace} {v : VisEntry},
      MovesAnchored ms tr → v ∈ (runMoves ms tr).2 →
      ∃ (m : Move) (tr0 : ExecTrace),
        m.LogsSessionCompletion tr0 ∧ v ∈ m.vis tr0 ∧ ∀ u ∈ m.vis tr0, u ∈ (runMoves ms tr).2
  | [], _, _, _, hv => nomatch hv
  | m :: _, tr, _, ⟨hm, hms⟩, hv =>
    (List.mem_append.mp hv).elim
      (fun hv1 => ⟨m, tr, hm, hv1, fun _ hu => List.mem_append_left _ hu⟩)
      (fun hv2 => let ⟨m', tr0, hm', hv', hsub⟩ := runMoves_mem_vis_anchored hms hv2
        ⟨m', tr0, hm', hv', fun u hu => List.mem_append_right _ (hsub u hu)⟩)

open scoped DY.Libsignal.Composed in
private theorem recv_msg_none_bind {α β : Type} (me : Participant) (s msgIdx : Nat)
    (k : DY.Libsignal.TripleRatchet.TRState → DY.Libsignal.TripleRatchet.TRSignalMsg →
      DY.Traceful α) (f : α → DY.Traceful β) (tr : ExecTrace)
    (hm : tr.getMessageSentAt msgIdx = none) :
    (((DY.PersistentLocalState.getLocalState me s >>= fun st =>
        DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx >>= k st) >>= f).run tr).2.val = tr := by
  simp only [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_getLocalState_tr_at (Inv := (· = tr)) me s tr rfl fun _ _ => ?_
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg; simp only [CompTrace.run_bind_assoc_snd]
  refine CompTrace.bind_receiveMessage_at (Inv := (· = tr)) msgIdx tr rfl fun msg hnet _ => ?_
  have hs : tr.getMessageSentAt msgIdx = some msg := by
    simp only [DY.Trace.getMessageSentAt_eq_1]; unfold CompTrace.NetMsgAt at hnet; rw [hnet]
  rw [hm] at hs; cases hs

private theorem decVis_accept_has_recv {tr tr' : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} {v : VisEntry}
    (hnone : tr.getMessageSentAt msgIdx = none → tr' = tr)
    (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped) :
    ∃ u ∈ decVis tr tr' stateIdx msgIdx wrapped, u.kind = .recv ∧
      (u.layout = .preKeyRecv ∨ (∃ eks, u.layout = .preKeyInner eks) ∨ u.layout = .whisper) := by
  rcases hm : tr.getMessageSentAt msgIdx with _ | b
  · rw [hnone hm] at hv; simp [decVis, hm, newRandoms, receivedPlaintext, newIndices] at hv
  · refine ⟨⟨.recv, [b], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper,
        none⟩, by simp [decVis, hm], rfl, ?_⟩
    cases wrapped <;> [exact .inr (.inr rfl); exact .inr (.inl ⟨_, rfl⟩)]

private theorem move_accept_has_recv {m : Move} {tr : ExecTrace} {v : VisEntry}
    (hanc : m.LogsSessionCompletion tr) (hv : v ∈ m.vis tr) (hk : v.kind = .accept) :
    ∃ u ∈ m.vis tr, u.kind = .recv ∧
      (u.layout = .preKeyRecv ∨ (∃ eks, u.layout = .preKeyInner eks) ∨ u.layout = .whisper) := by
  unfold Move.vis at hv ⊢
  rcases List.mem_append.mp hv with hv | hexp
  · match m, hanc, hv with
    | .aliceStart .., _, hv =>
      rcases List.mem_cons.mp (List.mem_of_mem_take hv) with rfl | hd
      · cases hk
      · exact absurd (hk.symm.trans (aliceDraws_kind _ _ hd)) (by decide)
    | .bobStart b _ kh _ mh _ _ shown, hanc, _ =>
      rcases shown with _ | _
      · exact absurd hanc.1 (by omega)
      · exact ⟨⟨.recv, received tr [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr).toList,
          .preKeyRecv, none⟩, List.mem_append_left _ (by simp [bobVis]), rfl, .inl rfl⟩
    | .encrypt .., _, hv =>
      rcases List.mem_append.mp hv with hd | hs
      · rcases encDraws_kind _ hd with h1 | h2 <;> exact absurd (hk.symm.trans ‹_›) (by decide)
      · simp only [↓reduceIte, encSend] at hs
        split at hs <;> [split at hs <;> (rcases List.mem_singleton.mp hs with rfl; cases hk);
          cases hs]
    | .encryptAbort .., _, hv | .encryptFail .., _, hv =>
      simp only [encVis, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hv
      rcases encDraws_kind _ hv with h1 | h2 <;> exact absurd (hk.symm.trans ‹_›) (by decide)
    | .decrypt me stateIdx msgIdx _ _ _, _, hv =>
      obtain ⟨u, hu, hku, hlu⟩ := decVis_accept_has_recv
        (fun hm => recv_msg_none_bind me stateIdx msgIdx _ _ tr hm) hv
      exact ⟨u, List.mem_append_left _ hu, hku, hlu⟩
    | .decryptSkipped me stateIdx msgIdx _ _ _ _, _, hv =>
      obtain ⟨u, hu, hku, hlu⟩ := decVis_accept_has_recv
        (fun hm => recv_msg_none_bind me stateIdx msgIdx _ _ tr hm) hv
      exact ⟨u, List.mem_append_left _ hu, hku, hlu⟩
    | .reject _, _, hv =>
      rcases List.mem_cons.mp hv with rfl | hd
      · cases hk
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; cases hk
    | .setup .., _, hv | .compromiseIK .., _, hv | .compromiseSPK .., _, hv
    | .compromisePQSPK .., _, hv | .compromiseOPK .., _, hv | .exposeKey .., _, hv
    | .exposeSpqr .., _, hv | .exposeSkipped .., _, hv | .attackerSend .., _, hv => cases hv
  · exact absurd (hk.symm.trans (exposures_kind_leak hexp)) (by decide)

private theorem forall2_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, _, hx => nomatch hx
  | _, _, .cons h hf, _, hx =>
    (List.mem_cons.mp hx).elim (· ▸ ⟨_, .head _, h⟩)
      fun hm => let ⟨y, hy, r⟩ := forall2_mem_left hf _ hm; ⟨y, .tail _ hy, r⟩

theorem not_compRefinesCli_rogue : ¬ CompRefinesCliMoves (fun _ (_ : Unit) => True) rogueRel := by
  intro href
  obtain ⟨S, hS⟩ := href cliWitnessInterp cliWitnessInterp_contracts () trivial
    testRecords testRecords_wf
  let t0 := CliTurn.init (initDirs cliWitnessInterp testRecords)
  have hd : t0.dirs testRecvPreKeyCall.party = filesOf bobInitFiles := by
    simp [t0, CliTurn.init, initDirs, testRecvPreKeyCall, testRecords_wf.1.symm, bobInitFiles]
  let inp : Inputs :=
    { argv := testRecvPreKeyCall.cmd.argv, dirs := partyDirs
      files := bobInitFiles ++ testRecvPreKeyCall.extra, stdin := auditPreKeyBytes }
  have hinp : InputsFor testRecvPreKeyCall (t0.dirs testRecvPreKeyCall.party) inp := by
    rw [hd]
    exact inputsFor_of_cliFilePaths testRecvPreKeyCall _ bobInitFiles_fp (fun _ h => nomatch h)
      bobInitFiles_bounded (fun _ h => nomatch h) (by dsimp only [testRecvPreKeyCall]; decide)
  have htr : CliTracesMoves (rogueRel cliWitnessInterp ()) cliWitnessInterp testRecords t0
      [.recv auditPreKeyBytes, .rng (List.replicate 32 0#8), .accept []]
      [(testRecords.bob, true)] := by
    simpa [cliEntryEvents, cliExitEvents, testRecvPreKeyCall] using
      CliTracesMoves.step (Rel := rogueRel cliWitnessInterp ()) (leaks := []) (code := 0) (out := [])
        (files := fun _ => none) (fun _ h => nomatch h) cliNextCall_testRecvPreKeyCall hinp rfl
        (CliTracesMoves.done _)
  have hfit : CallsMatchSchedules [(testRecords.bob, true)] [testRecords.bob] (fun _ => true) :=
    ⟨List.prefix_rfl, fun _ _ _ hk _ => by simp at hk⟩
  rcases hS _ _ htr [testRecords.bob] (fun _ => true) hfit with
    ⟨τhw, g, ms, hsplit, hmp⟩ | ⟨σ₁, e, σ₂, _, _, _, heq, _, hc⟩
  · obtain ⟨pieces, rfl⟩ : ∃ pieces : List HwBytes,
        τhw = .recv auditPreKeyBytes :: (pieces.map MachineEvent.rng ++ [.accept []]) := by
      cases hsplit with
      | keep _ h1 =>
        cases h1 with
        | keep hne _ => exact absurd rfl (hne _)
        | @split _ pieces _ _ _ _ h2 =>
          cases h2 with
          | keep _ h3 => cases h3; exact ⟨pieces, rfl⟩
    obtain ⟨vacc, hvacc_mem, hvacc_m⟩ := forall2_mem_left hmp.2.2.2.2.2 (.accept []) (by simp)
    have hvacc_k : vacc.kind = .accept := hvacc_m.1.symm
    have hvacc_ms : vacc ∈ (runMoves ms (setupTrace testRecords)).2 :=
      (List.mem_append.mp hvacc_mem).resolve_left fun hset =>
        absurd (hvacc_k.symm.trans (exposures_kind_leak
          (by simpa [ProtocolSetup.setupMove, Move.vis] using hset))) (by decide)
    obtain ⟨m, tr0, hm_anc, hv_m, hsub⟩ := runMoves_mem_vis_anchored hmp.2.1.2.2.1.2.1 hvacc_ms
    obtain ⟨u, hu_m, hu_k, hu_l⟩ := move_accept_has_recv hm_anc hv_m hvacc_k
    obtain ⟨e, he_mem, he_m⟩ := forall2_mem_left hmp.2.2.2.2.2.flip u (List.mem_append_right _ (hsub u hu_m))
    have he_eq : e = .recv auditPreKeyBytes := by
      have hk : eventKind e = .recv := he_m.1.trans hu_k
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he_mem
      rcases he_mem with rfl | ⟨_, _, rfl⟩ | rfl <;> [rfl; cases hk; cases hk]
    subst he_eq
    rcases hu_l with hpr | ⟨eks, hpi⟩ | hwh
    · simp only [hpr, PreKeyRecvOpkMatches, eventBytes] at he_m
      split at he_m <;> [obtain ⟨_, _, hp, _⟩ := he_m.2; obtain ⟨_, _, hp, _⟩ := he_m.2; exact he_m.2] <;>
        (rw [parsePreKeyWire_auditPreKeyBytes] at hp; cases hp)
    · simp only [hpi, eventBytes] at he_m
      obtain ⟨_, _, _, hp, _⟩ := he_m.2; rw [parsePreKeyWire_auditPreKeyBytes] at hp; cases hp
    · simp only [hwh, eventBytes] at he_m; obtain ⟨_, _, hb⟩ := he_m.2
      have hh := congrArg List.head? hb; change some wirePrekeyTag = some wireWhisperTag at hh
      cases hh
  · have he_mem : e ∈ σ₁ ++ e :: σ₂ := by simp
    rw [← heq] at he_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · simp only [auditPreKeyBytes, preKeyWire] at hc
      rcases hc.2 with ⟨htag, _⟩ | ⟨p, hp, _⟩
      · simp [wirePrekeyTag, wireWhisperTag] at htag
      · change parsePreKeyWire auditPreKeyBytes = some p at hp
        rw [parsePreKeyWire_auditPreKeyBytes] at hp; cases hp
    · exact hc
    · exact hc

theorem not_compAsmSecurityCli_rogue :
    ¬ CompAsmSecurityCliMoves (fun _ (_ : Unit) => True) rogueRel :=
  fun h => not_compRefinesCli_rogue (compRefinesCli_of_compAsmSecurityCli h)

/-! ## Dependency Checks -/

#print axioms DY.Libsignal.Composed.Refinement.Cli.CliReachable
#print axioms samePath_dot_aliases
#print axioms scrub_deletes_coins_and_bundle
#print axioms scrub_preserves_party_files
#print axioms clearSession_deletes_session_and_alias
#print axioms clearSession_preserves_non_session
#print axioms clearSession_bobOff_behavior
#print axioms leakRecords_bobOff
#print axioms not_cliNextCall_of_bobOff
#print axioms not_filesVisible_dot_or_stdio
#print axioms auditSessionBytes_wf
#print axioms cliNextCall_send_satisfiable
#print axioms cliNextCall_recv_whisper_satisfiable
#print axioms cliNextCall_recv_prekey_satisfiable
#print axioms cliTraces_clear_satisfiable
#print axioms cliTraces_stop_aborted_and_none_satisfiable
#print axioms not_cliNextCall_wrong_coinsLen
#print axioms not_canonicalPreKey_nil
#print axioms not_cliNextCall_init_when_session_exists
#print axioms not_cliNextCall_send_when_no_session
#print axioms coinSplit_multi_piece_and_tail_drop
#print axioms coinSplit_preserves_non_rng
#print axioms not_coinSplit_mismatched_send
#print axioms not_coinSplit_non_prefix_rng
#print axioms not_coinSplit_empty_piece
#print axioms callsFit_last_ok_free
#print axioms not_callsFit_wrong_party
#print axioms not_callsFit_wrong_intermediate_ok
#print axioms hooksAgree_cliWitness
#print axioms not_hooksAgree_flipped_pubKey
#print axioms not_hooksAgree_flipped_decaps
#print axioms not_compRefinesCliBinary_nil
#print axioms compRefinesCli_of_compAsmSecurityCli
#print axioms not_compRefinesCli_rogue
#print axioms not_compAsmSecurityCli_rogue
#print axioms live_cliTraces_stop_aborted_only
#print axioms not_filesVisible_slash_or_dotdot
#print axioms cliReachable_step_and_clear_satisfiable
end Symbolic.Proofs.Tests.Refinement.Cli.StmtAuditSym
